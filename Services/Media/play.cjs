const { execFileSync } = require('node:child_process')
const { createHash } = require('node:crypto')
const fs = require('node:fs')
const os = require('node:os')
const path = require('node:path')
const assert = require('node:assert/strict')
const { firefox } = require('playwright')

const sha256 = data => createHash('sha256').update(data).digest('hex')

function transcode(source, destination) {
  const pipeline = 'decodebin name=d d. ! queue ! videoconvert ! video/x-raw,format=I420 ! ' +
    'vp8enc deadline=1 target-bitrate=800000 ! queue ! mux. d. ! queue ! audioconvert ! ' +
    'audioresample ! audio/x-raw,rate=48000,channels=1 ! vorbisenc quality=0.7 ! queue ! mux. ' +
    'webmmux name=mux ! filesink'
  execFileSync('gst-launch-1.0', ['-q', 'filesrc', `location=${source}`, '!', ...pipeline.split(' '),
    `location=${destination}`], { timeout: 60000 })
  return fs.readFileSync(destination)
}

async function record(base64) {
  const video = document.createElement('video')
  const canvas = document.createElement('canvas')
  canvas.width = 32
  canvas.height = 18
  document.body.append(video, canvas)
  const pixels = canvas.getContext('2d', { willReadFrequently: true })
  const context = new AudioContext({ sampleRate: 48000 })
  const spectrum = context.createAnalyser()
  spectrum.fftSize = 4096
  spectrum.smoothingTimeConstant = 0
  const silent = context.createGain()
  silent.gain.value = 0
  context.createMediaElementSource(video).connect(spectrum).connect(silent).connect(context.destination)
  const bins = new Float32Array(spectrum.frequencyBinCount)
  const samples = new Float32Array(spectrum.fftSize)
  const frames = []
  let active = false
  function capture(now, meta) {
    spectrum.getFloatFrequencyData(bins)
    spectrum.getFloatTimeDomainData(samples)
    let peak = 16, power = 0, brightness = 0
    for (let i = 17; i < 222; ++i) if (bins[i] > bins[peak]) peak = i
    for (const sample of samples) power += sample * sample
    const rms = Math.sqrt(power / samples.length)
    const level = Math.min(100, Math.round(2000 * rms))
    if (level >= 70) active = true
    if (level <= 40) active = false
    pixels.drawImage(video, 0, 0, 32, 18)
    const rgba = pixels.getImageData(0, 0, 32, 18).data
    for (let i = 1; i < rgba.length; i += 4) brightness += rgba[i]
    frames.push({ pts: meta.mediaTime, time: video.currentTime, presented: meta.presentedFrames,
      now, display: meta.expectedDisplayTime, brightness, rms, level, active, peak,
      peakDb: Number.isFinite(bins[peak]) ? bins[peak] : null,
      hz: bins[peak] > -80 ? peak * context.sampleRate / spectrum.fftSize : null })
    if (!video.ended) video.requestVideoFrameCallback(capture)
  }
  const media = new Blob([Uint8Array.from(atob(base64), ch => ch.charCodeAt(0))], { type: 'video/webm' })
  const url = URL.createObjectURL(media)
  let timer
  try {
    const end = new Promise((resolve, reject) => {
      video.onended = () => resolve()
      video.onerror = () => reject(new Error(video.error.message))
      timer = setTimeout(() => reject(new Error('playback timeout')), 45000)
    })
    await context.resume()
    video.src = url
    video.requestVideoFrameCallback(capture)
    await Promise.all([video.play(), end])
    return { rate: context.sampleRate, duration: video.duration, dropped: video.getVideoPlaybackQuality().droppedVideoFrames,
      frames }
  } finally {
    clearTimeout(timer)
    URL.revokeObjectURL(url)
    await context.close()
  }
}

async function main() {
  const [source, output] = process.argv.slice(2)
  const digest = sha256(fs.readFileSync(source))
  assert.equal(digest, '90a5a8c7b310d99f92be1707a9d995988d73f73674aba094932c65e76e017920')
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'musiclib-play-'))
  try {
    const bytes = transcode(source, path.join(dir, 'clip.webm'))
    const browser = await firefox.launch({ firefoxUserPrefs: { 'media.autoplay.default': 0 } })
    try {
      const page = await browser.newPage()
      const run = await page.evaluate(record, bytes.toString('base64'))
      const log = { digest, webm: sha256(bytes), browser: browser.version(), fps: [24000, 1001], ...run }
      const raw = JSON.stringify(log) + '\n'
      fs.writeFileSync(output, raw, { flag: 'wx' })
      console.log(JSON.stringify({ sha256: sha256(raw), callbacks: run.frames.length, dropped: run.dropped }))
    } finally {
      await browser.close()
    }
  } finally {
    fs.rmSync(dir, { recursive: true, force: true })
  }
}
main().catch(error => {
  console.error(error)
  process.exitCode = 1
})
