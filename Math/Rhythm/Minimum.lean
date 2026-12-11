import Math.Rhythm.Palettes

/-! # Kernel-checked exclusions of all positive orders below 72

The packed bytes select a factor and a candidate missing translation.
Regenerate the hints with `python scripts/vuza_certificates.py`. -/

namespace Musiclib.Math.Rhythm.Vuza
open Search

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

private def b1_0 : Batch 1 :=
  batch 1 [0x0]
    0x0 (by decide +kernel)

private theorem order1 (A B : Finset (ZMod 1)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b1_0] (by decide +kernel) A B

private def b2_0 : Batch 2 :=
  batch 2 [0x0, 0x2]
    0x0 (by decide +kernel)

private theorem order2 (A B : Finset (ZMod 2)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b2_0] (by decide +kernel) A B

private def b3_0 : Batch 3 :=
  batch 3 [0x0, 0x6]
    0x0 (by decide +kernel)

private theorem order3 (A B : Finset (ZMod 3)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b3_0] (by decide +kernel) A B

private def b4_0 : Batch 4 :=
  batch 4 [0x0, 0x4, 0xa, 0xe]
    0x5050404 (by decide +kernel)

private theorem order4 (A B : Finset (ZMod 4)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b4_0] (by decide +kernel) A B

private def b5_0 : Batch 5 :=
  batch 5 [0x0, 0x1e]
    0x0 (by decide +kernel)

private theorem order5 (A B : Finset (ZMod 5)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b5_0] (by decide +kernel) A B

private def b6_0 : Batch 6 :=
  batch 6 [0x0, 0x8, 0x14, 0x1c, 0x22, 0x2a, 0x36, 0x3e]
    0x5050707040504050405040506060404 (by decide +kernel)

private theorem order6 (A B : Finset (ZMod 6)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b6_0] (by decide +kernel) A B

private def b7_0 : Batch 7 :=
  batch 7 [0x0, 0x7e]
    0x0 (by decide +kernel)

private theorem order7 (A B : Finset (ZMod 7)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b7_0] (by decide +kernel) A B

private def b8_0 : Batch 8 :=
  batch 8 [0x0, 0x10, 0x44, 0x54, 0xaa, 0xba, 0xee, 0xfe]
    0x9090909080908090809080908080808 (by decide +kernel)

private theorem order8 (A B : Finset (ZMod 8)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b8_0] (by decide +kernel) A B

private def b9_0 : Batch 9 :=
  batch 9 [0x0, 0x48, 0x1b6, 0x1fe]
    0x7070606 (by decide +kernel)

private theorem order9 (A B : Finset (ZMod 9)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b9_0] (by decide +kernel) A B

private def b10_0 : Batch 10 :=
  batch 10 [0x0, 0x20, 0x154, 0x174, 0x28a, 0x2aa, 0x3de, 0x3fe]
    0x5050b0b04050405040504050a0a0404 (by decide +kernel)

private theorem order10 (A B : Finset (ZMod 10)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b10_0] (by decide +kernel) A B

private def b11_0 : Batch 11 :=
  batch 11 [0x0, 0x7fe]
    0x0 (by decide +kernel)

private theorem order11 (A B : Finset (ZMod 11)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b11_0] (by decide +kernel) A B

private def b12_0 : Batch 12 :=
  batch 12 [0x0, 0x40, 0x110, 0x150, 0x208, 0x248, 0x318, 0x358]
    0xc0c0909080808090c0c09090808080d08080809080808090c0c0c0c08080808 (by decide +kernel)

private def b12_1 : Batch 12 :=
  batch 12 [0x404, 0x444, 0x514, 0x554, 0x60c, 0x64c, 0x71c, 0x75c]
    0x809090908080d0d0c0c09090808080d0809090908080d0d0808080908080809 (by decide +kernel)

private def b12_2 : Batch 12 :=
  batch 12 [0x8a2, 0x8e2, 0x9b2, 0x9f2, 0xaaa, 0xaea, 0xbba, 0xbfa]
    0x8090909080909090c0c0909080808090c09090908080d0d0c0c090908080809 (by decide +kernel)

private def b12_3 : Batch 12 :=
  batch 12 [0xca6, 0xce6, 0xdb6, 0xdf6, 0xeae, 0xeee, 0xfbe, 0xffe]
    0x90909090d0d0d0d08090909080909090c09090908080d0d0809090908080d0d (by decide +kernel)

private theorem order12 (A B : Finset (ZMod 12)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b12_0, b12_1, b12_2, b12_3] (by decide +kernel) A B

private def b13_0 : Batch 13 :=
  batch 13 [0x0, 0x1ffe]
    0x0 (by decide +kernel)

private theorem order13 (A B : Finset (ZMod 13)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b13_0] (by decide +kernel) A B

private def b14_0 : Batch 14 :=
  batch 14 [0x0, 0x80, 0x1554, 0x15d4, 0x2a2a, 0x2aaa, 0x3f7e, 0x3ffe]
    0x5050f0f04050405040504050e0e0404 (by decide +kernel)

private theorem order14 (A B : Finset (ZMod 14)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b14_0] (by decide +kernel) A B

private def b15_0 : Batch 15 :=
  batch 15 [0x0, 0x420, 0x1248, 0x1668, 0x6996, 0x6db6, 0x7bde, 0x7ffe]
    0x7070b0b06070607060706070a0a0606 (by decide +kernel)

private theorem order15 (A B : Finset (ZMod 15)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b15_0] (by decide +kernel) A B

private def b16_0 : Batch 16 :=
  batch 16 [0x0, 0x100, 0x1010, 0x1110, 0x4444, 0x4544, 0x5454, 0x5554]
    0x101111101111101011101011101011101011101010101010 (by decide +kernel)

private def b16_1 : Batch 16 :=
  batch 16 [0xaaaa, 0xabaa, 0xbaba, 0xbbba, 0xeeee, 0xefee, 0xfefe, 0xfffe]
    0x111111111111101111101111101111101111101011101011 (by decide +kernel)

private theorem order16 (A B : Finset (ZMod 16)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b16_0, b16_1] (by decide +kernel) A B

private def b17_0 : Batch 17 :=
  batch 17 [0x0, 0x1fffe]
    0x0 (by decide +kernel)

private theorem order17 (A B : Finset (ZMod 17)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b17_0] (by decide +kernel) A B

private def b18_0 : Batch 18 :=
  batch 18 [0x0, 0x200, 0x1040, 0x1240, 0x8008, 0x8208, 0x9048, 0x9248]
    0xc0c0d0d0c0c13130c0c0c0d0c0c0c0d0c0c0c0d0c0c0c0d121212120c0c0c0c (by decide +kernel)

private def b18_1 : Batch 18 :=
  batch 18 [0x14514, 0x14714, 0x15554, 0x15754, 0x1c51c, 0x1c71c, 0x1d55c, 0x1d75c]
    0xc0d0d0d0c0d0d0d0c0c0d0d0c0c0d0d0c0d0d0d0c0d0d0d0c0c0d0d0c0c0d0d (by decide +kernel)

private def b18_2 : Batch 18 :=
  batch 18 [0x228a2, 0x22aa2, 0x238e2, 0x23ae2, 0x2a8aa, 0x2aaaa, 0x2b8ea, 0x2baea]
    0xc0c0d0d0c0c0d0d0c0c0c0d0c0c0c0d0c0c0d0d0c0c0d0d0c0c0c0d0c0c0c0d (by decide +kernel)

private def b18_3 : Batch 18 :=
  batch 18 [0x36db6, 0x36fb6, 0x37df6, 0x37ff6, 0x3edbe, 0x3efbe, 0x3fdfe, 0x3fffe]
    0xd0d0d0d131313130c0d0d0d0c0d0d0d0c0d0d0d0c0d0d0d12120d0d0c0c0d0d (by decide +kernel)

private theorem order18 (A B : Finset (ZMod 18)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b18_0, b18_1, b18_2, b18_3] (by decide +kernel) A B

private def b19_0 : Batch 19 :=
  batch 19 [0x0, 0x7fffe]
    0x0 (by decide +kernel)

private theorem order19 (A B : Finset (ZMod 19)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b19_0] (by decide +kernel) A B

private def b20_0 : Batch 20 :=
  batch 20 [0x0, 0x400, 0x8020, 0x8420, 0x11110, 0x11510, 0x19130, 0x19530]
    0x808090908080909080809090808090914141409080808151414141408080808 (by decide +kernel)

private def b20_1 : Batch 20 :=
  batch 20 [0x44044, 0x44444, 0x4c064, 0x4c464, 0x55154, 0x55554, 0x5d174, 0x5d574]
    0x809090908151515080909090815151514141409080808090808080908080809 (by decide +kernel)

private def b20_2 : Batch 20 :=
  batch 20 [0xa2a8a, 0xa2e8a, 0xaaaaa, 0xaaeaa, 0xb3b9a, 0xb3f9a, 0xbbbba, 0xbbfba]
    0x809090908090909080909090815151514141409080808091414140908080809 (by decide +kernel)

private def b20_3 : Batch 20 :=
  batch 20 [0xe6ace, 0xe6ece, 0xeeaee, 0xeeeee, 0xf7bde, 0xf7fde, 0xffbfe, 0xffffe]
    0x909090915151515140909090815151508080909080809090808090908080909 (by decide +kernel)

private theorem order20 (A B : Finset (ZMod 20)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b20_0, b20_1, b20_2, b20_3] (by decide +kernel) A B

private def b21_0 : Batch 21 :=
  batch 21 [0x0, 0x4080, 0x49248, 0x4d2c8, 0x1b2d36, 0x1b6db6, 0x1fbf7e, 0x1ffffe]
    0x7070f0f06070607060706070e0e0606 (by decide +kernel)

private theorem order21 (A B : Finset (ZMod 21)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b21_0] (by decide +kernel) A B

private def b22_0 : Batch 22 :=
  batch 22 [0x0, 0x800, 0x155554, 0x155d54, 0x2aa2aa, 0x2aaaaa, 0x3ff7fe, 0x3ffffe]
    0x5051717040504050405040516160404 (by decide +kernel)

private theorem order22 (A B : Finset (ZMod 22)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b22_0] (by decide +kernel) A B

private def b23_0 : Batch 23 :=
  batch 23 [0x0, 0x7ffffe]
    0x0 (by decide +kernel)

private theorem order23 (A B : Finset (ZMod 23)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b23_0] (by decide +kernel) A B

private def b24_0 : Batch 24 :=
  batch 24 [0x0, 0x1000, 0x10100, 0x11100, 0x40040, 0x41040, 0x50140, 0x51140]
    0x181818181111101010101011181818181111101010101019101010101011101010101011181818181818101010101010 (by decide +kernel)

private def b24_1 : Batch 24 :=
  batch 24 [0x100010, 0x101010, 0x110110, 0x111110, 0x140050, 0x141050, 0x150150, 0x151150]
    0x101010111111101010101919181818181111101010101019101010111111101010101919101010101011101010101011 (by decide +kernel)

private def b24_2 : Batch 24 :=
  batch 24 [0x208208, 0x209208, 0x218308, 0x219308, 0x248248, 0x249248, 0x258348, 0x259348]
    0x181811111111101010191919181811111111101010191919181818181111101010101019181818181111101010101019 (by decide +kernel)

private def b24_3 : Batch 24 :=
  batch 24 [0x308218, 0x309218, 0x318318, 0x319318, 0x348258, 0x349258, 0x358358, 0x359358]
    0x181811111111101010191919181811111111101010191919101010111111101010101919181818181111101010101019 (by decide +kernel)

private def b24_4 : Batch 24 :=
  batch 24 [0x404404, 0x405404, 0x414504, 0x415504, 0x444444, 0x445444, 0x454544, 0x455544]
    0x101010111111101010111111181818181111101010101011181818111111101010101919181818181111101010101011 (by decide +kernel)

private def b24_5 : Batch 24 :=
  batch 24 [0x504414, 0x505414, 0x514514, 0x515514, 0x544454, 0x545454, 0x554554, 0x555554]
    0x101111111111101019191919101010111111101010111111181818111111101010101919101010111111101010101919 (by decide +kernel)

private def b24_6 : Batch 24 :=
  batch 24 [0x60c60c, 0x60d60c, 0x61c70c, 0x61d70c, 0x64c64c, 0x64d64c, 0x65c74c, 0x65d74c]
    0x181811111111101010191919181811111111101010191919181818111111101010101919181818181111101010101019 (by decide +kernel)

private def b24_7 : Batch 24 :=
  batch 24 [0x70c61c, 0x70d61c, 0x71c71c, 0x71d71c, 0x74c65c, 0x74d65c, 0x75c75c, 0x75d75c]
    0x101111111111101019191919181811111111101010111111181818111111101010101919101010111111101010101911 (by decide +kernel)

private def b24_8 : Batch 24 :=
  batch 24 [0x8a28a2, 0x8a38a2, 0x8b29a2, 0x8b39a2, 0x8e28e2, 0x8e38e2, 0x8f29e2, 0x8f39e2]
    0x101811111111101010111111181811111111101010191919101010111111101010101919181818181111101010101011 (by decide +kernel)

private def b24_9 : Batch 24 :=
  batch 24 [0x9a28b2, 0x9a38b2, 0x9b29b2, 0x9b39b2, 0x9e28f2, 0x9e38f2, 0x9f29f2, 0x9f39f2]
    0x181111111111101019191919181811111111101010191919181818111111101010101919181818111111101010101919 (by decide +kernel)

private def b24_10 : Batch 24 :=
  batch 24 [0xaaaaaa, 0xaabaaa, 0xababaa, 0xabbbaa, 0xaeaaea, 0xaebaea, 0xafabea, 0xafbbea]
    0x181811111111101010111111181811111111101010191919101010111111101010111111181818181111101010101011 (by decide +kernel)

private def b24_11 : Batch 24 :=
  batch 24 [0xbaaaba, 0xbababa, 0xbbabba, 0xbbbbba, 0xbeaafa, 0xbebafa, 0xbfabfa, 0xbfbbfa]
    0x101111111111101019191919181811111111101010191919101111111111101019191919101010111111101010111111 (by decide +kernel)

private def b24_12 : Batch 24 :=
  batch 24 [0xca6ca6, 0xca7ca6, 0xcb6da6, 0xcb7da6, 0xce6ce6, 0xce7ce6, 0xcf6de6, 0xcf7de6]
    0x181111111111101019191919181811111111101010111111181818111111101010101919181818111111101010101919 (by decide +kernel)

private def b24_13 : Batch 24 :=
  batch 24 [0xda6cb6, 0xda7cb6, 0xdb6db6, 0xdb7db6, 0xde6cf6, 0xde7cf6, 0xdf6df6, 0xdf7df6]
    0x181111111111101019191919181111111111101019191919181818111111101010101919181818111111101010101919 (by decide +kernel)

private def b24_14 : Batch 24 :=
  batch 24 [0xeaeeae, 0xeafeae, 0xebefae, 0xebffae, 0xeeeeee, 0xeefeee, 0xefefee, 0xefffee]
    0x101111111111101111111111181811111111101010111111181111111111101019191919181811111111101010111111 (by decide +kernel)

private def b24_15 : Batch 24 :=
  batch 24 [0xfaeebe, 0xfafebe, 0xfbefbe, 0xfbffbe, 0xfeeefe, 0xfefefe, 0xffeffe, 0xfffffe]
    0x111111111111191919191919101111111111101111111111181111111111101019191919101111111111101019191919 (by decide +kernel)

private theorem order24 (A B : Finset (ZMod 24)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b24_0, b24_1, b24_2, b24_3, b24_4, b24_5, b24_6, b24_7,
    b24_8, b24_9, b24_10, b24_11, b24_12, b24_13, b24_14, b24_15] (by decide +kernel) A B

private def b25_0 : Batch 25 :=
  batch 25 [0x0, 0x108420, 0x1ef7bde, 0x1fffffe]
    0xb0b0a0a (by decide +kernel)

private theorem order25 (A B : Finset (ZMod 25)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b25_0] (by decide +kernel) A B

private def b26_0 : Batch 26 :=
  batch 26 [0x0, 0x2000, 0x1555554, 0x1557554, 0x2aa8aaa, 0x2aaaaaa, 0x3ffdffe, 0x3fffffe]
    0x5051b1b04050405040504051a1a0404 (by decide +kernel)

private theorem order26 (A B : Finset (ZMod 26)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b26_0] (by decide +kernel) A B

private def b27_0 : Batch 27 :=
  batch 27 [0x0, 0x40200, 0x1209048, 0x1249248, 0x6db6db6, 0x6df6fb6, 0x7fbfdfe, 0x7fffffe]
    0x13131313121312131213121312121212 (by decide +kernel)

private theorem order27 (A B : Finset (ZMod 27)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b27_0] (by decide +kernel) A B

private def b28_0 : Batch 28 :=
  batch 28 [0x0, 0x4000, 0x200080, 0x204080, 0x1111110, 0x1115110, 0x1311190, 0x1315190]
    0x80809090808090908080909080809091c1c1c090808081d1c1c1c1c08080808 (by decide +kernel)

private def b28_1 : Batch 28 :=
  batch 28 [0x4440444, 0x4444444, 0x46404c4, 0x46444c4, 0x5551554, 0x5555554, 0x57515d4, 0x57555d4]
    0x8090909081d1d1d08090909081d1d1d1c1c1c09080808090808080908080809 (by decide +kernel)

private def b28_2 : Batch 28 :=
  batch 28 [0xa8aaa2a, 0xa8aea2a, 0xaaaaaaa, 0xaaaeaaa, 0xb9bbb3a, 0xb9bfb3a, 0xbbbbbba, 0xbbbfbba]
    0x80909090809090908090909081d1d1d1c1c1c09080808091c1c1c0908080809 (by decide +kernel)

private def b28_3 : Batch 28 :=
  batch 28 [0xeceae6e, 0xeceee6e, 0xeeeaeee, 0xeeeeeee, 0xfdfbf7e, 0xfdfff7e, 0xfffbffe, 0xffffffe]
    0x90909091d1d1d1d1c090909081d1d1d08080909080809090808090908080909 (by decide +kernel)

private theorem order28 (A B : Finset (ZMod 28)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b28_0, b28_1, b28_2, b28_3] (by decide +kernel) A B

private def b29_0 : Batch 29 :=
  batch 29 [0x0, 0x1ffffffe]
    0x0 (by decide +kernel)

private theorem order29 (A B : Finset (ZMod 29)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b29_0] (by decide +kernel) A B

private def b30_0 : Batch 30 :=
  batch 30 [0x0, 0x8000, 0x100400, 0x108400, 0x1041040, 0x1049040, 0x1141440, 0x1149440]
    0xc0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d14141414140d14141414140d1e1e1e1e1e1e0c0c0c0c0c0c (by decide +kernel)

private def b30_1 : Batch 30 :=
  batch 30 [0x2000020, 0x2008020, 0x2100420, 0x2108420, 0x3041060, 0x3049060, 0x3141460, 0x3149460]
    0x1414140d0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d1414140d0d0d0c0c0c0c1f1f0c0c0c0c0c150c0c0c0c0c15 (by decide +kernel)

private def b30_2 : Batch 30 :=
  batch 30 [0x8200208, 0x8208208, 0x8300608, 0x8308608, 0x9241248, 0x9249248, 0x9341648, 0x9349648]
    0xc0c0d0d0d0d0c0c0c1f1f1f0c0c0d0d0d0d0c0c0c1f1f1f14141414140d14141414141f0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_3 : Batch 30 :=
  batch 30 [0xa200228, 0xa208228, 0xa300628, 0xa308628, 0xb241268, 0xb249268, 0xb341668, 0xb349668]
    0xc0c0d0d0d0d0c0c0c1f1f1f0c0c0d0d0d0d0c0c0c1f1f1f1414140d0d0d0c0c0c0c1f1f0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_4 : Batch 30 :=
  batch 30 [0x14414114, 0x1441c114, 0x14514514, 0x1451c514, 0x15455154, 0x1545d154, 0x15555554, 0x1555d554]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0c1515150c0c0c1515150c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_5 : Batch 30 :=
  batch 30 [0x16414134, 0x1641c134, 0x16514534, 0x1651c534, 0x17455174, 0x1745d174, 0x17555574, 0x1755d574]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0c1515150c0c0c1515151414140d0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_6 : Batch 30 :=
  batch 30 [0x1c61431c, 0x1c61c31c, 0x1c71471c, 0x1c71c71c, 0x1d65535c, 0x1d65d35c, 0x1d75575c, 0x1d75d75c]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c0c1515150c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_7 : Batch 30 :=
  batch 30 [0x1e61433c, 0x1e61c33c, 0x1e71473c, 0x1e71c73c, 0x1f65537c, 0x1f65d37c, 0x1f75577c, 0x1f75d77c]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d1414140d0d0d0c0c0c0d0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_8 : Batch 30 :=
  batch 30 [0x208a2882, 0x208aa882, 0x209a2c82, 0x209aac82, 0x218e38c2, 0x218eb8c2, 0x219e3cc2, 0x219ebcc2]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0c0d0d0d0c0c0c1515150c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_9 : Batch 30 :=
  batch 30 [0x228a28a2, 0x228aa8a2, 0x229a2ca2, 0x229aaca2, 0x238e38e2, 0x238eb8e2, 0x239e3ce2, 0x239ebce2]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d1414140d0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_10 : Batch 30 :=
  batch 30 [0x28aa2a8a, 0x28aaaa8a, 0x28ba2e8a, 0x28baae8a, 0x29ae3aca, 0x29aebaca, 0x29be3eca, 0x29bebeca]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0c1515151414140d0d0d1414140d0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_11 : Batch 30 :=
  batch 30 [0x2aaa2aaa, 0x2aaaaaaa, 0x2aba2eaa, 0x2abaaeaa, 0x2bae3aea, 0x2baebaea, 0x2bbe3eea, 0x2bbebeea]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d1414140d0d0d1414140d0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b30_12 : Batch 30 :=
  batch 30 [0x34cb6996, 0x34cbe996, 0x34db6d96, 0x34dbed96, 0x35cf79d6, 0x35cff9d6, 0x35df7dd6, 0x35dffdd6]
    0xc0d0d0d0d0d0c0d0d0d0d0d1e1e0d0d0d0d0c0c0c1515151e1e1e0d0d0d0c0c0c0c0d0d1e1e1e0d0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_13 : Batch 30 :=
  batch 30 [0x36cb69b6, 0x36cbe9b6, 0x36db6db6, 0x36dbedb6, 0x37cf79f6, 0x37cff9f6, 0x37df7df6, 0x37dffdf6]
    0xc0d0d0d0d0d0c0d0d0d0d0d1e15151515150c15151515151e1e1e0d0d0d0c0c0c0c0d0d1e1e1e0d0d0d0c0c0c0c0d0d (by decide +kernel)

private def b30_14 : Batch 30 :=
  batch 30 [0x3ceb6b9e, 0x3cebeb9e, 0x3cfb6f9e, 0x3cfbef9e, 0x3def7bde, 0x3deffbde, 0x3dff7fde, 0x3dffffde]
    0x140d0d0d0d0d140d0d0d0d0d1e1e0d0d0d0d0c0c0c1515150c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0c151515 (by decide +kernel)

private def b30_15 : Batch 30 :=
  batch 30 [0x3eeb6bbe, 0x3eebebbe, 0x3efb6fbe, 0x3efbefbe, 0x3fef7bfe, 0x3feffbfe, 0x3fff7ffe, 0x3ffffffe]
    0xd0d0d0d0d0d1f1f1f1f1f1f0c15151515150c15151515150c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d (by decide +kernel)

private theorem order30 (A B : Finset (ZMod 30)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b30_0, b30_1, b30_2, b30_3, b30_4, b30_5, b30_6, b30_7,
    b30_8, b30_9, b30_10, b30_11, b30_12, b30_13, b30_14, b30_15] (by decide +kernel) A B

private def b31_0 : Batch 31 :=
  batch 31 [0x0, 0x7ffffffe]
    0x0 (by decide +kernel)

private theorem order31 (A B : Finset (ZMod 31)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b31_0] (by decide +kernel) A B

private def b32_0 : Batch 32 :=
  batch 32 [0x0, 0x10000, 0x1000100, 0x1010100, 0x10101010, 0x10111010, 0x11101110, 0x11111110]
    0x2020212120202121202020212020202120202021202020212020202020202020 (by decide +kernel)

private def b32_1 : Batch 32 :=
  batch 32 [0x44444444, 0x44454444, 0x45444544, 0x45454544, 0x54545454, 0x54555454, 0x55545554, 0x55555554]
    0x2021212120212121202021212020212120202121202021212020202120202021 (by decide +kernel)

private def b32_2 : Batch 32 :=
  batch 32 [0xaaaaaaaa, 0xaaabaaaa, 0xabaaabaa, 0xabababaa, 0xbabababa, 0xbabbbaba, 0xbbbabbba, 0xbbbbbbba]
    0x2021212120212121202021212020212120202121202021212020202120202021 (by decide +kernel)

private def b32_3 : Batch 32 :=
  batch 32 [0xeeeeeeee, 0xeeefeeee, 0xefeeefee, 0xefefefee, 0xfefefefe, 0xfefffefe, 0xfffefffe, 0xfffffffe]
    0x2121212121212121202121212021212120212121202121212020212120202121 (by decide +kernel)

private theorem order32 (A B : Finset (ZMod 32)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b32_0, b32_1, b32_2, b32_3] (by decide +kernel) A B

private def b33_0 : Batch 33 :=
  batch 33 [0x0, 0x400800, 0x49249248, 0x49649a48, 0x1b69b65b6, 0x1b6db6db6, 0x1ffbff7fe, 0x1fffffffe]
    0x7071717060706070607060716160606 (by decide +kernel)

private theorem order33 (A B : Finset (ZMod 33)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b33_0] (by decide +kernel) A B

private def b34_0 : Batch 34 :=
  batch 34 [0x0, 0x20000, 0x155555554, 0x155575554, 0x2aaa8aaaa, 0x2aaaaaaaa, 0x3fffdfffe, 0x3fffffffe]
    0x5052323040504050405040522220404 (by decide +kernel)

private theorem order34 (A B : Finset (ZMod 34)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b34_0] (by decide +kernel) A B

private def b35_0 : Batch 35 :=
  batch 35 [0x0, 0x10204080, 0x42108420, 0x5230c4a0, 0x7adcf3b5e, 0x7bdef7bde, 0x7efdfbf7e, 0x7fffffffe]
    0xb0b0f0f0a0b0a0b0a0b0a0b0e0e0a0a (by decide +kernel)

private theorem order35 (A B : Finset (ZMod 35)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b35_0] (by decide +kernel) A B

private def b36_0 : Batch 36 :=
  batch 36 [0x0, 0x40000, 0x1001000, 0x1041000, 0x8000200, 0x8040200, 0x9001200, 0x9041200]
    0x2424242424191918181818181819242424242419191818181818182518181818181819181818181818192424242424242418181818181818 (by decide +kernel)

private def b36_1 : Batch 36 :=
  batch 36 [0x40000040, 0x40040040, 0x41001040, 0x41041040, 0x48000240, 0x48040240, 0x49001240, 0x49041240]
    0x1818181819191918181818182525242424242419191818181818182518181818191919181818181825251818181818181918181818181819 (by decide +kernel)

private def b36_2 : Batch 36 :=
  batch 36 [0x110110110, 0x110150110, 0x111111110, 0x111151110, 0x118110310, 0x118150310, 0x119111310, 0x119151310]
    0x1818181919191918181819191919242424242419191818181818191918181819191919181818191919191818181818191918181818181919 (by decide +kernel)

private def b36_3 : Batch 36 :=
  batch 36 [0x150110150, 0x150150150, 0x151111150, 0x151151150, 0x158110350, 0x158150350, 0x159111350, 0x159151350]
    0x1818181919191918181819191919242424242419191818181818191918181819191919181818191919191818181818191918181818181919 (by decide +kernel)

private def b36_4 : Batch 36 :=
  batch 36 [0x200208008, 0x200248008, 0x201209008, 0x201249008, 0x208208208, 0x208248208, 0x209209208, 0x209249208]
    0x1818181819191918181818191919242424242419191818181818181924242424191919181818181825252424242424191918181818181819 (by decide +kernel)

private def b36_5 : Batch 36 :=
  batch 36 [0x240208048, 0x240248048, 0x241209048, 0x241249048, 0x248208248, 0x248248248, 0x249209248, 0x249249248]
    0x1818191919191918181825252525181818181919191818181819191924242424191919181818181825251818181819191918181818182525 (by decide +kernel)

private def b36_6 : Batch 36 :=
  batch 36 [0x310318118, 0x310358118, 0x311319118, 0x311359118, 0x318318318, 0x318358318, 0x319319318, 0x319359318]
    0x1818181919191918181819191919242424242419191818181818191918181819191919181818191919192424242424191918181818181919 (by decide +kernel)

private def b36_7 : Batch 36 :=
  batch 36 [0x350318158, 0x350358158, 0x351319158, 0x351359158, 0x358318358, 0x358358358, 0x359319358, 0x359359358]
    0x1818191919191918181819191919181818181919191818181819191918181819191919181818191919191818181819191918181818181919 (by decide +kernel)

private def b36_8 : Batch 36 :=
  batch 36 [0x404404404, 0x404444404, 0x405405404, 0x405445404, 0x40c404604, 0x40c444604, 0x40d405604, 0x40d445604]
    0x1818181819191918181818191919242424242419191818181818181918181818191919181818181919191818181818181918181818181819 (by decide +kernel)

private def b36_9 : Batch 36 :=
  batch 36 [0x444404444, 0x444444444, 0x445405444, 0x445445444, 0x44c404644, 0x44c444644, 0x44d405644, 0x44d445644]
    0x1818181819191918181818191919242424242425251818181818181918181818191919181818181919191818181818181918181818181819 (by decide +kernel)

private def b36_10 : Batch 36 :=
  batch 36 [0x514514514, 0x514554514, 0x515515514, 0x515555514, 0x51c514714, 0x51c554714, 0x51d515714, 0x51d555714]
    0x1818181919191918181819191919242424241919191818181818191918181819191919181818191919192424242419191918181818181919 (by decide +kernel)

private def b36_11 : Batch 36 :=
  batch 36 [0x554514554, 0x554554554, 0x555515554, 0x555555554, 0x55c514754, 0x55c554754, 0x55d515754, 0x55d555754]
    0x1819191919191918182525252525181818191919191818181919191918191919191919181825252525251818181919191918181819191919 (by decide +kernel)

private def b36_12 : Batch 36 :=
  batch 36 [0x60460c40c, 0x60464c40c, 0x60560d40c, 0x60564d40c, 0x60c60c60c, 0x60c64c60c, 0x60d60d60c, 0x60d64d60c]
    0x1818181819191918181818191919242424242419191818181818181918181818191919181818181919192424242424191918181818181819 (by decide +kernel)

private def b36_13 : Batch 36 :=
  batch 36 [0x64460c44c, 0x64464c44c, 0x64560d44c, 0x64564d44c, 0x64c60c64c, 0x64c64c64c, 0x64d60d64c, 0x64d64d64c]
    0x1818191919191918181825252525181818181919191818181819191918181818191919181818182525251818181819191918181818182525 (by decide +kernel)

private def b36_14 : Batch 36 :=
  batch 36 [0x71471c51c, 0x71475c51c, 0x71571d51c, 0x71575d51c, 0x71c71c71c, 0x71c75c71c, 0x71d71d71c, 0x71d75d71c]
    0x1818181919191918181819191919242424241919191818181818191918181819191919181818191919192424242419191918181818181919 (by decide +kernel)

private def b36_15 : Batch 36 :=
  batch 36 [0x75471c55c, 0x75475c55c, 0x75571d55c, 0x75575d55c, 0x75c71c75c, 0x75c75c75c, 0x75d71d75c, 0x75d75d75c]
    0x1819191919191918182525252525181818191919191818181919191918191919191919181825252525251818181919191918181819191919 (by decide +kernel)

private def b36_16 : Batch 36 :=
  batch 36 [0x8a28a28a2, 0x8a28e28a2, 0x8a38a38a2, 0x8a38e38a2, 0x8aa8a2aa2, 0x8aa8e2aa2, 0x8ab8a3aa2, 0x8ab8e3aa2]
    0x1818181819191918181818191919242424242419191818181818181918181818191919181818181919192424242424191918181818181819 (by decide +kernel)

private def b36_17 : Batch 36 :=
  batch 36 [0x8e28a28e2, 0x8e28e28e2, 0x8e38a38e2, 0x8e38e38e2, 0x8ea8a2ae2, 0x8ea8e2ae2, 0x8eb8a3ae2, 0x8eb8e3ae2]
    0x1818191919191918181825252525181818181919191818181819191918181919191919181818252525251818181819191918181818191919 (by decide +kernel)

private def b36_18 : Batch 36 :=
  batch 36 [0x9b29b29b2, 0x9b29f29b2, 0x9b39b39b2, 0x9b39f39b2, 0x9ba9b2bb2, 0x9ba9f2bb2, 0x9bb9b3bb2, 0x9bb9f3bb2]
    0x2424191919191918181819191919242424191919191818181919191918181819191919181818191919192424242419191918181818181919 (by decide +kernel)

private def b36_19 : Batch 36 :=
  batch 36 [0x9f29b29f2, 0x9f29f29f2, 0x9f39b39f2, 0x9f39f39f2, 0x9fa9b2bf2, 0x9fa9f2bf2, 0x9fb9b3bf2, 0x9fb9f3bf2]
    0x1819191919191918182525252525181818191919191818181919191918191919191919181825252525251818181819191918181818191919 (by decide +kernel)

private def b36_20 : Batch 36 :=
  batch 36 [0xaa2aaa8aa, 0xaa2aea8aa, 0xaa3aab8aa, 0xaa3aeb8aa, 0xaaaaaaaaa, 0xaaaaeaaaa, 0xaabaabaaa, 0xaabaebaaa]
    0x1818181819191918181818191919242424242419191818181818181918181818191919181818181919192424242424191918181818181819 (by decide +kernel)

private def b36_21 : Batch 36 :=
  batch 36 [0xae2aaa8ea, 0xae2aea8ea, 0xae3aab8ea, 0xae3aeb8ea, 0xaeaaaaaea, 0xaeaaeaaea, 0xaebaabaea, 0xaebaebaea]
    0x1818191919191918181825252525181818181919191818181819191918181919191919181818252525251818181819191918181818191919 (by decide +kernel)

private def b36_22 : Batch 36 :=
  batch 36 [0xbb2bba9ba, 0xbb2bfa9ba, 0xbb3bbb9ba, 0xbb3bfb9ba, 0xbbabbabba, 0xbbabfabba, 0xbbbbbbbba, 0xbbbbfbbba]
    0x1819191919191918191919191919181818191919191818181919191918191919191919242425252525251818181919191918181819191919 (by decide +kernel)

private def b36_23 : Batch 36 :=
  batch 36 [0xbf2bba9fa, 0xbf2bfa9fa, 0xbf3bbb9fa, 0xbf3bfb9fa, 0xbfabbabfa, 0xbfabfabfa, 0xbfbbbbbfa, 0xbfbbfbbfa]
    0x1819191919191918191919191919181818191919191818181919191918191919191919181825252525251818181919191918181819191919 (by decide +kernel)

private def b36_24 : Batch 36 :=
  batch 36 [0xca6ca6ca6, 0xca6ce6ca6, 0xca7ca7ca6, 0xca7ce7ca6, 0xcaeca6ea6, 0xcaece6ea6, 0xcafca7ea6, 0xcafce7ea6]
    0x1818191919191918181819191919181818181919191818181819191918181819191919181818191919191818181819191918181818181919 (by decide +kernel)

private def b36_25 : Batch 36 :=
  batch 36 [0xce6ca6ce6, 0xce6ce6ce6, 0xce7ca7ce6, 0xce7ce7ce6, 0xceeca6ee6, 0xceece6ee6, 0xcefca7ee6, 0xcefce7ee6]
    0x1818191919191918182525252525181818181919191818181819191918181919191919181825252525251818181819191918181818191919 (by decide +kernel)

private def b36_26 : Batch 36 :=
  batch 36 [0xdb6db6db6, 0xdb6df6db6, 0xdb7db7db6, 0xdb7df7db6, 0xdbedb6fb6, 0xdbedf6fb6, 0xdbfdb7fb6, 0xdbfdf7fb6]
    0x2424191919191918181819191919242419191919191818182525252518181819191919181818191919192424242419191918181818181919 (by decide +kernel)

private def b36_27 : Batch 36 :=
  batch 36 [0xdf6db6df6, 0xdf6df6df6, 0xdf7db7df6, 0xdf7df7df6, 0xdfedb6ff6, 0xdfedf6ff6, 0xdffdb7ff6, 0xdffdf7ff6]
    0x1819191919191918182525252525242419191919191818182525252518191919191919181825252525251818181919191918181819191919 (by decide +kernel)

private def b36_28 : Batch 36 :=
  batch 36 [0xea6eaecae, 0xea6eeecae, 0xea7eafcae, 0xea7eefcae, 0xeaeeaeeae, 0xeaeeeeeae, 0xeafeafeae, 0xeafeefeae]
    0x1818191919191918181919191919181818181919191818181819191918181919191919181825252525251818181819191918181818191919 (by decide +kernel)

private def b36_29 : Batch 36 :=
  batch 36 [0xee6eaecee, 0xee6eeecee, 0xee7eafcee, 0xee7eefcee, 0xeeeeaeeee, 0xeeeeeeeee, 0xeefeafeee, 0xeefeefeee]
    0x1818191919191918181919191919181818181919191818181819191918181919191919181825252525251818181819191918181818191919 (by decide +kernel)

private def b36_30 : Batch 36 :=
  batch 36 [0xfb6fbedbe, 0xfb6ffedbe, 0xfb7fbfdbe, 0xfb7fffdbe, 0xfbefbefbe, 0xfbeffefbe, 0xfbffbffbe, 0xfbfffffbe]
    0x1819191919191918191919191919242419191919191818181919191924191919191919181825252525252424191919191918181819191919 (by decide +kernel)

private def b36_31 : Batch 36 :=
  batch 36 [0xff6fbedfe, 0xff6ffedfe, 0xff7fbfdfe, 0xff7fffdfe, 0xffefbeffe, 0xffeffeffe, 0xffffbfffe, 0xffffffffe]
    0x1919191919191925252525252525181919191919191819191919191924191919191919181825252525251819191919191918182525252525 (by decide +kernel)

private theorem order36 (A B : Finset (ZMod 36)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b36_0, b36_1, b36_2, b36_3, b36_4, b36_5, b36_6, b36_7,
    b36_8, b36_9, b36_10, b36_11, b36_12, b36_13, b36_14, b36_15,
    b36_16, b36_17, b36_18, b36_19, b36_20, b36_21, b36_22, b36_23,
    b36_24, b36_25, b36_26, b36_27, b36_28, b36_29, b36_30, b36_31] (by decide +kernel) A B

private def b37_0 : Batch 37 :=
  batch 37 [0x0, 0x1ffffffffe]
    0x0 (by decide +kernel)

private theorem order37 (A B : Finset (ZMod 37)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b37_0] (by decide +kernel) A B

private def b38_0 : Batch 38 :=
  batch 38 [0x0, 0x80000, 0x1555555554, 0x15555d5554, 0x2aaaa2aaaa, 0x2aaaaaaaaa, 0x3ffff7fffe, 0x3ffffffffe]
    0x5052727040504050405040526260404 (by decide +kernel)

private theorem order38 (A B : Finset (ZMod 38)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b38_0] (by decide +kernel) A B

private def b39_0 : Batch 39 :=
  batch 39 [0x0, 0x4002000, 0x1249249248, 0x124d24b248, 0x6db2db4db6, 0x6db6db6db6, 0x7ffbffdffe, 0x7ffffffffe]
    0x7071b1b06070607060706071a1a0606 (by decide +kernel)

private theorem order39 (A B : Finset (ZMod 39)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b39_0] (by decide +kernel) A B

private def b40_0 : Batch 40 :=
  batch 40 [0x0, 0x100000, 0x40000400, 0x40100400, 0x101010100, 0x101110100, 0x141010500, 0x141110500]
    0x101010101111101010101111101010101111101010101111282828282811101010101029282828282828101010101010 (by decide +kernel)

private def b40_1 : Batch 40 :=
  batch 40 [0x802008020, 0x802108020, 0x842008420, 0x842108420, 0x903018120, 0x903118120, 0x943018520, 0x943118520]
    0x282828111111101010102929101010101111101010101111282828111111101010102929282828282811101010101029 (by decide +kernel)

private def b40_2 : Batch 40 :=
  batch 40 [0x1010001010, 0x1010101010, 0x1050001410, 0x1050101410, 0x1111011110, 0x1111111110, 0x1151011510, 0x1151111510]
    0x101011111111101010292929101011111111101010292929282828282811101010101011101010101011101010101011 (by decide +kernel)

private def b40_3 : Batch 40 :=
  batch 40 [0x1812009030, 0x1812109030, 0x1852009430, 0x1852109430, 0x1913019130, 0x1913119130, 0x1953019530, 0x1953119530]
    0x101011111111101010292929101011111111101010292929282828111111101010102929282828282811101010101029 (by decide +kernel)

private def b40_4 : Batch 40 :=
  batch 40 [0x4404444044, 0x4404544044, 0x4444444444, 0x4444544444, 0x4505454144, 0x4505554144, 0x4545454544, 0x4545554544]
    0x101011111111101011111111101010111111101010292929282828282811101010101011282828282811101010101011 (by decide +kernel)

private def b40_5 : Batch 40 :=
  batch 40 [0x4c0644c064, 0x4c0654c064, 0x4c4644c464, 0x4c4654c464, 0x4d0745c164, 0x4d0755c164, 0x4d4745c564, 0x4d4755c564]
    0x101011111111101011111111101010111111101010292929282828111111101010102929282828281111101010101029 (by decide +kernel)

private def b40_6 : Batch 40 :=
  batch 40 [0x5414445054, 0x5414545054, 0x5454445454, 0x5454545454, 0x5515455154, 0x5515555154, 0x5555455554, 0x5555555554]
    0x101111111111102929292929282811111111101010292929101010101111101010101111101010101111101010101111 (by decide +kernel)

private def b40_7 : Batch 40 :=
  batch 40 [0x5c1644d074, 0x5c1654d074, 0x5c5644d474, 0x5c5654d474, 0x5d1745d174, 0x5d1755d174, 0x5d5745d574, 0x5d5755d574]
    0x101111111111102929292929282811111111101010292929282828111111101010111111101010111111101010101111 (by decide +kernel)

private def b40_8 : Batch 40 :=
  batch 40 [0xa2a8aa2a8a, 0xa2a8ba2a8a, 0xa2e8aa2e8a, 0xa2e8ba2e8a, 0xa3a9ab2b8a, 0xa3a9bb2b8a, 0xa3e9ab2f8a, 0xa3e9bb2f8a]
    0x101011111111101010111111101010111111101010292929282828111111101010102929282828282811101010101011 (by decide +kernel)

private def b40_9 : Batch 40 :=
  batch 40 [0xaaaaaaaaaa, 0xaaaabaaaaa, 0xaaeaaaaeaa, 0xaaeabaaeaa, 0xababababaa, 0xababbbabaa, 0xabebabafaa, 0xabebbbafaa]
    0x101011111111101011111111101011111111101011111111282828111111101010102929282828282811101010101011 (by decide +kernel)

private def b40_10 : Batch 40 :=
  batch 40 [0xb2b8aa3a9a, 0xb2b8ba3a9a, 0xb2f8aa3e9a, 0xb2f8ba3e9a, 0xb3b9ab3b9a, 0xb3b9bb3b9a, 0xb3f9ab3f9a, 0xb3f9bb3f9a]
    0x281111111111101029292929282811111111101010292929282828111111101010111111101010101111101010101111 (by decide +kernel)

private def b40_11 : Batch 40 :=
  batch 40 [0xbabaaababa, 0xbababababa, 0xbafaaabeba, 0xbafababeba, 0xbbbbabbbba, 0xbbbbbbbbba, 0xbbfbabbfba, 0xbbfbbbbfba]
    0x101111111111102929292929101111111111102929292929282828111111101010111111101010101111101010101111 (by decide +kernel)

private def b40_12 : Batch 40 :=
  batch 40 [0xe6acee6ace, 0xe6acfe6ace, 0xe6ecee6ece, 0xe6ecfe6ece, 0xe7adef6bce, 0xe7adff6bce, 0xe7edef6fce, 0xe7edff6fce]
    0x281111111111102929292929282811111111101010292929282828111111101010101111282828111111101010101111 (by decide +kernel)

private def b40_13 : Batch 40 :=
  batch 40 [0xeeaeeeeaee, 0xeeaefeeaee, 0xeeeeeeeeee, 0xeeeefeeeee, 0xefafefebee, 0xefafffebee, 0xefefefefee, 0xefefffefee]
    0x101111111111101111111111101111111111102929292929282828111111101010101111282828111111101010101111 (by decide +kernel)

private def b40_14 : Batch 40 :=
  batch 40 [0xf6bcee7ade, 0xf6bcfe7ade, 0xf6fcee7ede, 0xf6fcfe7ede, 0xf7bdef7bde, 0xf7bdff7bde, 0xf7fdef7fde, 0xf7fdff7fde]
    0x281111111111102929292929282811111111101010292929101011111111101011111111282811111111101010292929 (by decide +kernel)

private def b40_15 : Batch 40 :=
  batch 40 [0xfebeeefafe, 0xfebefefafe, 0xfefeeefefe, 0xfefefefefe, 0xffbfeffbfe, 0xffbffffbfe, 0xffffeffffe, 0xfffffffffe]
    0x111111111111292929292929281111111111102929292929101011111111101011111111101011111111101011111111 (by decide +kernel)

private theorem order40 (A B : Finset (ZMod 40)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b40_0, b40_1, b40_2, b40_3, b40_4, b40_5, b40_6, b40_7,
    b40_8, b40_9, b40_10, b40_11, b40_12, b40_13, b40_14, b40_15] (by decide +kernel) A B

private def b41_0 : Batch 41 :=
  batch 41 [0x0, 0x1fffffffffe]
    0x0 (by decide +kernel)

private theorem order41 (A B : Finset (ZMod 41)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b41_0] (by decide +kernel) A B

private def b42_0 : Batch 42 :=
  batch 42 [0x0, 0x200000, 0x10004000, 0x10204000, 0x800000080, 0x800200080, 0x810004080, 0x810204080]
    0x1c1c1c1c0d0d0c0c0c0c2b2b0c0c0c0c0c1d0c0c0c0c0c1d1c1c1c1c1c0d1c1c1c1c1c0d2a2a2a2a2a2a0c0c0c0c0c0c (by decide +kernel)

private def b42_1 : Batch 42 :=
  batch 42 [0x1041041040, 0x1041241040, 0x1051045040, 0x1051245040, 0x18410410c0, 0x18412410c0, 0x18510450c0, 0x18512450c0]
    0xc0c0c0d0d0d0c0c0c2b2b2b0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d (by decide +kernel)

private def b42_2 : Batch 42 :=
  batch 42 [0x8208008208, 0x8208208208, 0x821800c208, 0x821820c208, 0x8a08008288, 0x8a08208288, 0x8a1800c288, 0x8a1820c288]
    0x1c1c1c1c0d0d0c0c0c0c2b2b0c0c0c0c0c0d0c0c0c0c0c0d1c1c1c1c1c0d1c1c1c1c1c0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b42_3 : Batch 42 :=
  batch 42 [0x9249049248, 0x9249249248, 0x925904d248, 0x925924d248, 0x9a490492c8, 0x9a492492c8, 0x9a5904d2c8, 0x9a5924d2c8]
    0xc0c0d0d0d0d0c0c2b2b2b2b0c0c0d0d0d0d0c0c2b2b2b2b0c0c0d0d0d0d0c0c2b2b2b2b0c0c0d0d0d0d0c0c2b2b2b2b (by decide +kernel)

private def b42_4 : Batch 42 :=
  batch 42 [0x14504510514, 0x14504710514, 0x14514514514, 0x14514714514, 0x14d04510594, 0x14d04710594, 0x14d14514594, 0x14d14714594]
    0x1c1c1c1c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b42_5 : Batch 42 :=
  batch 42 [0x15545551554, 0x15545751554, 0x15555555554, 0x15555755554, 0x15d455515d4, 0x15d457515d4, 0x15d555555d4, 0x15d557555d4]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c1d1d1d1d0c0c1d1d1d1d0c0d0d0d0d0d0c0d0d0d0d0d0c0c1d1d1d1d0c0c1d1d1d1d (by decide +kernel)

private def b42_6 : Batch 42 :=
  batch 42 [0x1c70c51871c, 0x1c70c71871c, 0x1c71c51c71c, 0x1c71c71c71c, 0x1cf0c51879c, 0x1cf0c71879c, 0x1cf1c51c79c, 0x1cf1c71c79c]
    0xc0c0c1c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b42_7 : Batch 42 :=
  batch 42 [0x1d74d55975c, 0x1d74d75975c, 0x1d75d55d75c, 0x1d75d75d75c, 0x1df4d5597dc, 0x1df4d7597dc, 0x1df5d55d7dc, 0x1df5d75d7dc]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c1d1d1d1d (by decide +kernel)

private def b42_8 : Batch 42 :=
  batch 42 [0x220a28a2822, 0x220a2aa2822, 0x220b28a6822, 0x220b2aa6822, 0x228a28a28a2, 0x228a2aa28a2, 0x228b28a68a2, 0x228b2aa68a2]
    0x1c1c1c1c0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b42_9 : Batch 42 :=
  batch 42 [0x230e38e3862, 0x230e3ae3862, 0x230f38e7862, 0x230f3ae7862, 0x238e38e38e2, 0x238e3ae38e2, 0x238f38e78e2, 0x238f3ae78e2]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c1d0d0d0d (by decide +kernel)

private def b42_10 : Batch 42 :=
  batch 42 [0x2a2aa8aaa2a, 0x2a2aaaaaa2a, 0x2a2ba8aea2a, 0x2a2baaaea2a, 0x2aaaa8aaaaa, 0x2aaaaaaaaaa, 0x2aaba8aeaaa, 0x2aabaaaeaaa]
    0x1c1c1c1c0d0d1c1c1c1c0d0d0c0c0c0c0c0d0c0c0c0c0c0d1c1c1c1c0d0d1c1c1c1c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b42_11 : Batch 42 :=
  batch 42 [0x2b2eb8eba6a, 0x2b2ebaeba6a, 0x2b2fb8efa6a, 0x2b2fbaefa6a, 0x2baeb8ebaea, 0x2baebaebaea, 0x2bafb8efaea, 0x2bafbaefaea]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c1d1d1d1d (by decide +kernel)

private def b42_12 : Batch 42 :=
  batch 42 [0x365a6db2d36, 0x365a6fb2d36, 0x365b6db6d36, 0x365b6fb6d36, 0x36da6db2db6, 0x36da6fb2db6, 0x36db6db6db6, 0x36db6fb6db6]
    0x2a2a2a2a0d0d0c0c0c0c0d0d2a2a2a2a0d0d0c0c0c0c0d0d2a2a2a2a0d0d0c0c0c0c0d0d2a2a2a2a0d0d0c0c0c0c0d0d (by decide +kernel)

private def b42_13 : Batch 42 :=
  batch 42 [0x375e7df3d76, 0x375e7ff3d76, 0x375f7df7d76, 0x375f7ff7d76, 0x37de7df3df6, 0x37de7ff3df6, 0x37df7df7df6, 0x37df7ff7df6]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c1d1d1d1d1d0c1d1d1d1d1d0c0d0d0d0d0d0c0d0d0d0d0d2a2a0d0d0d0d0c0c1d1d1d1d (by decide +kernel)

private def b42_14 : Batch 42 :=
  batch 42 [0x3e7aedbaf3e, 0x3e7aefbaf3e, 0x3e7bedbef3e, 0x3e7befbef3e, 0x3efaedbafbe, 0x3efaefbafbe, 0x3efbedbefbe, 0x3efbefbefbe]
    0xc0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d2a2a2a0d0d0d0c0c0c0d0d0d (by decide +kernel)

private def b42_15 : Batch 42 :=
  batch 42 [0x3f7efdfbf7e, 0x3f7efffbf7e, 0x3f7ffdfff7e, 0x3f7ffffff7e, 0x3ffefdfbffe, 0x3ffefffbffe, 0x3ffffdffffe, 0x3fffffffffe]
    0xd0d0d0d0d0d2b2b2b2b2b2b0c1d1d1d1d1d0c1d1d1d1d1d1c0d0d0d0d0d1c0d0d0d0d0d2a2a0d0d0d0d0c0c1d1d1d1d (by decide +kernel)

private theorem order42 (A B : Finset (ZMod 42)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b42_0, b42_1, b42_2, b42_3, b42_4, b42_5, b42_6, b42_7,
    b42_8, b42_9, b42_10, b42_11, b42_12, b42_13, b42_14, b42_15] (by decide +kernel) A B

private def b43_0 : Batch 43 :=
  batch 43 [0x0, 0x7fffffffffe]
    0x0 (by decide +kernel)

private theorem order43 (A B : Finset (ZMod 43)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b43_0] (by decide +kernel) A B

private def b44_0 : Batch 44 :=
  batch 44 [0x0, 0x400000, 0x200000800, 0x200400800, 0x11111111110, 0x11111511110, 0x11311111910, 0x11311511910]
    0x80809090808090908080909080809092c2c2c090808082d2c2c2c2c08080808 (by decide +kernel)

private def b44_1 : Batch 44 :=
  batch 44 [0x44444044444, 0x44444444444, 0x44644044c44, 0x44644444c44, 0x55555155554, 0x55555555554, 0x55755155d54, 0x55755555d54]
    0x8090909082d2d2d08090909082d2d2d2c2c2c09080808090808080908080809 (by decide +kernel)

private def b44_2 : Batch 44 :=
  batch 44 [0xaa8aaaaa2aa, 0xaa8aaeaa2aa, 0xaaaaaaaaaaa, 0xaaaaaeaaaaa, 0xbb9bbbbb3ba, 0xbb9bbfbb3ba, 0xbbbbbbbbbba, 0xbbbbbfbbbba]
    0x80909090809090908090909082d2d2d2c2c2c09080808092c2c2c0908080809 (by decide +kernel)

private def b44_3 : Batch 44 :=
  batch 44 [0xeeceeaee6ee, 0xeeceeeee6ee, 0xeeeeeaeeeee, 0xeeeeeeeeeee, 0xffdffbff7fe, 0xffdfffff7fe, 0xfffffbffffe, 0xffffffffffe]
    0x90909092d2d2d2d2c090909082d2d2d08080909080809090808090908080909 (by decide +kernel)

private theorem order44 (A B : Finset (ZMod 44)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b44_0, b44_1, b44_2, b44_3] (by decide +kernel) A B

private def b45_0 : Batch 45 :=
  batch 45 [0x0, 0x40008000, 0x1008040200, 0x1048048200, 0x10802100420, 0x10842108420, 0x1180a140620, 0x1184a148620]
    0x1e1e13131212121f1e1e13131212121f12121213121212131e1e1e1e12121212 (by decide +kernel)

private def b45_1 : Batch 45 :=
  batch 45 [0x48201201048, 0x48241209048, 0x49209241248, 0x49249249248, 0x58a03301468, 0x58a43309468, 0x59a0b341668, 0x59a4b349668]
    0x1213131312121f1f1e1e13131212121f1213131312121f1f1212121312121213 (by decide +kernel)

private def b45_2 : Batch 45 :=
  batch 45 [0x1a65b4cb6996, 0x1a65f4cbe996, 0x1a75bccf6b96, 0x1a75fccfeb96, 0x1b6db6db6db6, 0x1b6df6dbedb6, 0x1b7dbedf6fb6, 0x1b7dfedfefb6]
    0x12131313121313131e1e1313121212131e13131312121f1f1e1e131312121213 (by decide +kernel)

private def b45_3 : Batch 45 :=
  batch 45 [0x1ee7b5eb79de, 0x1ee7f5ebf9de, 0x1ef7bdef7bde, 0x1ef7fdeffbde, 0x1fefb7fb7dfe, 0x1feff7fbfdfe, 0x1fffbfff7ffe, 0x1ffffffffffe]
    0x131313131f1f1f1f12131313121313131e13131312121f1f1e13131312121f1f (by decide +kernel)

private theorem order45 (A B : Finset (ZMod 45)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b45_0, b45_1, b45_2, b45_3] (by decide +kernel) A B

private def b46_0 : Batch 46 :=
  batch 46 [0x0, 0x800000, 0x155555555554, 0x155555d55554, 0x2aaaaa2aaaaa, 0x2aaaaaaaaaaa, 0x3fffff7ffffe, 0x3ffffffffffe]
    0x5052f2f04050405040504052e2e0404 (by decide +kernel)

private theorem order46 (A B : Finset (ZMod 46)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b46_0] (by decide +kernel) A B

private def b47_0 : Batch 47 :=
  batch 47 [0x0, 0x7ffffffffffe]
    0x0 (by decide +kernel)

private theorem order47 (A B : Finset (ZMod 47)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b47_0] (by decide +kernel) A B

private def b48_0 : Batch 48 :=
  batch 48 [0x0, 0x1000000, 0x100010000, 0x101010000, 0x1000001000, 0x1001001000, 0x1100011000, 0x1101011000]
    0x30303030303021212020202020202021303030303030212120202020202020312020202020202021202020202020202130303030303030302020202020202020 (by decide +kernel)

private def b48_1 : Batch 48 :=
  batch 48 [0x10000000100, 0x10001000100, 0x10100010100, 0x10101010100, 0x11000001100, 0x11001001100, 0x11100011100, 0x11101011100]
    0x20202020202121212020202020203131303030303030212120202020202020312020202020212121202020202020313120202020202020212020202020202021 (by decide +kernel)

private def b48_2 : Batch 48 :=
  batch 48 [0x40040040040, 0x40041040040, 0x40140050040, 0x40141050040, 0x41040041040, 0x41041041040, 0x41140051040, 0x41141051040]
    0x30303030212121212020202020313131303030302121212120202020203131313030303030302121202020202020203130303030303021212020202020202031 (by decide +kernel)

private def b48_3 : Batch 48 :=
  batch 48 [0x50040040140, 0x50041040140, 0x50140050140, 0x50141050140, 0x51040041140, 0x51041041140, 0x51140051140, 0x51141051140]
    0x30303030212121212020202020313131303030302121212120202020203131312020202020212121202020202020313130303030303021212020202020202031 (by decide +kernel)

private def b48_4 : Batch 48 :=
  batch 48 [0x100010100010, 0x100011100010, 0x100110110010, 0x100111110010, 0x101010101010, 0x101011101010, 0x101110111010, 0x101111111010]
    0x20202020202121212020202020212121303030303030212120202020202020213030303030212121202020202020313130303030303021212020202020202021 (by decide +kernel)

private def b48_5 : Batch 48 :=
  batch 48 [0x110010100110, 0x110011100110, 0x110110110110, 0x110111110110, 0x111010101110, 0x111011101110, 0x111110111110, 0x111111111110]
    0x20202021212121212020202031313131202020202021212120202020202121213030303030212121202020202020313120202020202121212020202020203131 (by decide +kernel)

private def b48_6 : Batch 48 :=
  batch 48 [0x140050140050, 0x140051140050, 0x140150150050, 0x140151150050, 0x141050141050, 0x141051141050, 0x141150151050, 0x141151151050]
    0x30303030212121212020202020313131303030302121212120202020203131313030303030212121202020202020313130303030303021212020202020202031 (by decide +kernel)

private def b48_7 : Batch 48 :=
  batch 48 [0x150050140150, 0x150051140150, 0x150150150150, 0x150151150150, 0x151050141150, 0x151051141150, 0x151150151150, 0x151151151150]
    0x20202021212121212020202031313131303030302121212120202020202121213030303030212121202020202020313120202020202121212020202020203121 (by decide +kernel)

private def b48_8 : Batch 48 :=
  batch 48 [0x208208208208, 0x208209208208, 0x208308218208, 0x208309218208, 0x209208209208, 0x209209209208, 0x209308219208, 0x209309219208]
    0x30303030212121212020202020313131303030302121212120202020203131313030303030302121202020202020202130303030303021212020202020202031 (by decide +kernel)

private def b48_9 : Batch 48 :=
  batch 48 [0x218208208308, 0x218209208308, 0x218308218308, 0x218309218308, 0x219208209308, 0x219209209308, 0x219308219308, 0x219309219308]
    0x30303030212121212020202020313131303030302121212120202020203131312020202020212121202020202020313130303030303021212020202020202021 (by decide +kernel)

private def b48_10 : Batch 48 :=
  batch 48 [0x248248248248, 0x248249248248, 0x248348258248, 0x248349258248, 0x249248249248, 0x249249249248, 0x249348259248, 0x249349259248]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_11 : Batch 48 :=
  batch 48 [0x258248248348, 0x258249248348, 0x258348258348, 0x258349258348, 0x259248249348, 0x259249249348, 0x259348259348, 0x259349259348]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_12 : Batch 48 :=
  batch 48 [0x308218308218, 0x308219308218, 0x308318318218, 0x308319318218, 0x309218309218, 0x309219309218, 0x309318319218, 0x309319319218]
    0x30303030212121212020202020313131303030302121212120202020203131313030303030212121202020202020313130303030302121212020202020202031 (by decide +kernel)

private def b48_13 : Batch 48 :=
  batch 48 [0x318218308318, 0x318219308318, 0x318318318318, 0x318319318318, 0x319218309318, 0x319219309318, 0x319318319318, 0x319319319318]
    0x20202021212121212020202031313131303030302121212120202020202121213030303030212121202020202020313120202020202121212020202020203131 (by decide +kernel)

private def b48_14 : Batch 48 :=
  batch 48 [0x348258348258, 0x348259348258, 0x348358358258, 0x348359358258, 0x349258349258, 0x349259349258, 0x349358359258, 0x349359359258]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_15 : Batch 48 :=
  batch 48 [0x358258348358, 0x358259348358, 0x358358358358, 0x358359358358, 0x359258349358, 0x359259349358, 0x359358359358, 0x359359359358]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_16 : Batch 48 :=
  batch 48 [0x404404404404, 0x404405404404, 0x404504414404, 0x404505414404, 0x405404405404, 0x405405405404, 0x405504415404, 0x405505415404]
    0x20202030212121212020202020212121303030302121212120202020203131312020202020212121202020202020313130303030303021212020202020202021 (by decide +kernel)

private def b48_17 : Batch 48 :=
  batch 48 [0x414404404504, 0x414405404504, 0x414504414504, 0x414505414504, 0x415404405504, 0x415405405504, 0x415504415504, 0x415505415504]
    0x30303030212121212020202020313131303030302121212120202020203131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_18 : Batch 48 :=
  batch 48 [0x444444444444, 0x444445444444, 0x444544454444, 0x444545454444, 0x445444445444, 0x445445445444, 0x445544455444, 0x445545455444]
    0x30303030212121212020202020212121303030302121212120202020203131312020202020212121202020202021212130303030303021212020202020202021 (by decide +kernel)

private def b48_19 : Batch 48 :=
  batch 48 [0x454444444544, 0x454445444544, 0x454544454544, 0x454545454544, 0x455444445544, 0x455445445544, 0x455544455544, 0x455545455544]
    0x20202021212121212020202031313131303030302121212120202020203131312020202121212121202020203131313120202020202121212020202020212121 (by decide +kernel)

private def b48_20 : Batch 48 :=
  batch 48 [0x504414504414, 0x504415504414, 0x504514514414, 0x504515514414, 0x505414505414, 0x505415505414, 0x505514515414, 0x505515515414]
    0x30303021212121212020202031313131303030302121212120202020202121213030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_21 : Batch 48 :=
  batch 48 [0x514414504514, 0x514415504514, 0x514514514514, 0x514515514514, 0x515414505514, 0x515415505514, 0x515514515514, 0x515515515514]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_22 : Batch 48 :=
  batch 48 [0x544454544454, 0x544455544454, 0x544554554454, 0x544555554454, 0x545454545454, 0x545455545454, 0x545554555454, 0x545555555454]
    0x20202021212121212020202121212121303030302121212120202020202121213030302121212121202020203131313130303030212121212020202020212121 (by decide +kernel)

private def b48_23 : Batch 48 :=
  batch 48 [0x554454544554, 0x554455544554, 0x554554554554, 0x554555554554, 0x555454545554, 0x555455545554, 0x555554555554, 0x555555555554]
    0x20212121212121212020313131313131202020212121212120202021212121213030302121212121202020203131313120202021212121212020202031313131 (by decide +kernel)

private def b48_24 : Batch 48 :=
  batch 48 [0x60c60c60c60c, 0x60c60d60c60c, 0x60c70c61c60c, 0x60c70d61c60c, 0x60d60c60d60c, 0x60d60d60d60c, 0x60d70c61d60c, 0x60d70d61d60c]
    0x20202021212121212020202020313131303030212121212120202020203131312020202020212121202020202020313130303030302121212020202020202031 (by decide +kernel)

private def b48_25 : Batch 48 :=
  batch 48 [0x61c60c60c70c, 0x61c60d60c70c, 0x61c70c61c70c, 0x61c70d61c70c, 0x61d60c60d70c, 0x61d60d60d70c, 0x61d70c61d70c, 0x61d70d61d70c]
    0x30303021212121212020202020313131303030212121212120202020203131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_26 : Batch 48 :=
  batch 48 [0x64c64c64c64c, 0x64c64d64c64c, 0x64c74c65c64c, 0x64c74d65c64c, 0x64d64c64d64c, 0x64d64d64d64c, 0x64d74c65d64c, 0x64d74d65d64c]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202021212130303030212121212020202020313131 (by decide +kernel)

private def b48_27 : Batch 48 :=
  batch 48 [0x65c64c64c74c, 0x65c64d64c74c, 0x65c74c65c74c, 0x65c74d65c74c, 0x65d64c64d74c, 0x65d64d64d74c, 0x65d74c65d74c, 0x65d74d65d74c]
    0x30302121212121212020203131313131303021212121212120202031313131312020202121212121202020203131313130303030212121212020202020212121 (by decide +kernel)

private def b48_28 : Batch 48 :=
  batch 48 [0x70c61c70c61c, 0x70c61d70c61c, 0x70c71c71c61c, 0x70c71d71c61c, 0x70d61c70d61c, 0x70d61d70d61c, 0x70d71c71d61c, 0x70d71d71d61c]
    0x30303021212121212020202031313131303030302121212120202020203131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_29 : Batch 48 :=
  batch 48 [0x71c61c70c71c, 0x71c61d70c71c, 0x71c71c71c71c, 0x71c71d71c71c, 0x71d61c70d71c, 0x71d61d70d71c, 0x71d71c71d71c, 0x71d71d71d71c]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_30 : Batch 48 :=
  batch 48 [0x74c65c74c65c, 0x74c65d74c65c, 0x74c75c75c65c, 0x74c75d75c65c, 0x74d65c74d65c, 0x74d65d74d65c, 0x74d75c75d65c, 0x74d75d75d65c]
    0x30302121212121212020202121212121303021212121212120202031313131313030302121212121202020203131313130303021212121212020202020313131 (by decide +kernel)

private def b48_31 : Batch 48 :=
  batch 48 [0x75c65c74c75c, 0x75c65d74c75c, 0x75c75c75c75c, 0x75c75d75c75c, 0x75d65c74d75c, 0x75d65d74d75c, 0x75d75c75d75c, 0x75d75d75d75c]
    0x20212121212121212020313131313131303021212121212120202021212121213030302121212121202020203131313120202021212121212020202031313131 (by decide +kernel)

private def b48_32 : Batch 48 :=
  batch 48 [0x8a28a28a28a2, 0x8a28a38a28a2, 0x8a29a28b28a2, 0x8a29a38b28a2, 0x8a38a28a38a2, 0x8a38a38a38a2, 0x8a39a28b38a2, 0x8a39a38b38a2]
    0x30303030212121212020202020212121303030302121212120202020203131312020202020212121202020202020313130303030303021212020202020202021 (by decide +kernel)

private def b48_33 : Batch 48 :=
  batch 48 [0x8b28a28a29a2, 0x8b28a38a29a2, 0x8b29a28b29a2, 0x8b29a38b29a2, 0x8b38a28a39a2, 0x8b38a38a39a2, 0x8b39a28b39a2, 0x8b39a38b39a2]
    0x30303021212121212020202020313131303030302121212120202020203131313030303030212121202020202020313120202020202121212020202020203131 (by decide +kernel)

private def b48_34 : Batch 48 :=
  batch 48 [0x8e28e28e28e2, 0x8e28e38e28e2, 0x8e29e28f28e2, 0x8e29e38f28e2, 0x8e38e28e38e2, 0x8e38e38e38e2, 0x8e39e28f38e2, 0x8e39e38f38e2]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_35 : Batch 48 :=
  batch 48 [0x8f28e28e29e2, 0x8f28e38e29e2, 0x8f29e28f29e2, 0x8f29e38f29e2, 0x8f38e28e39e2, 0x8f38e38e39e2, 0x8f39e28f39e2, 0x8f39e38f39e2]
    0x30302121212121212020203131313131303021212121212120202031313131313030302121212121202020203131313130303030212121212020202020313131 (by decide +kernel)

private def b48_36 : Batch 48 :=
  batch 48 [0x9a28b29a28b2, 0x9a28b39a28b2, 0x9a29b29b28b2, 0x9a29b39b28b2, 0x9a38b29a38b2, 0x9a38b39a38b2, 0x9a39b29b38b2, 0x9a39b39b38b2]
    0x20202021212121212020202031313131303030302121212120202020202121213030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_37 : Batch 48 :=
  batch 48 [0x9b28b29a29b2, 0x9b28b39a29b2, 0x9b29b29b29b2, 0x9b29b39b29b2, 0x9b38b29a39b2, 0x9b38b39a39b2, 0x9b39b29b39b2, 0x9b39b39b39b2]
    0x30303021212121212020202031313131202020212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_38 : Batch 48 :=
  batch 48 [0x9e28f29e28f2, 0x9e28f39e28f2, 0x9e29f29f28f2, 0x9e29f39f28f2, 0x9e38f29e38f2, 0x9e38f39e38f2, 0x9e39f29f38f2, 0x9e39f39f38f2]
    0x30302121212121212020203131313131303021212121212120202031313131313030302121212121202020202031313130303021212121212020202020313131 (by decide +kernel)

private def b48_39 : Batch 48 :=
  batch 48 [0x9f28f29e29f2, 0x9f28f39e29f2, 0x9f29f29f29f2, 0x9f29f39f29f2, 0x9f38f29e39f2, 0x9f38f39e39f2, 0x9f39f29f39f2, 0x9f39f39f39f2]
    0x30212121212121212020203131313131303021212121212120202021212121213030302121212121202020202031313130303021212121212020202020212121 (by decide +kernel)

private def b48_40 : Batch 48 :=
  batch 48 [0xaaaaaaaaaaaa, 0xaaaaabaaaaaa, 0xaaabaaabaaaa, 0xaaabababaaaa, 0xaabaaaaabaaa, 0xaabaabaabaaa, 0xaabbaaabbaaa, 0xaabbababbaaa]
    0x30303030212121212020202020212121303030302121212120202020203131312020202020212121202020202021212130303030303021212020202020202021 (by decide +kernel)

private def b48_41 : Batch 48 :=
  batch 48 [0xabaaaaaaabaa, 0xabaaabaaabaa, 0xababaaababaa, 0xabababababaa, 0xabbaaaaabbaa, 0xabbaabaabbaa, 0xabbbaaabbbaa, 0xabbbababbbaa]
    0x20202021212121212020202031313131303030302121212120202020203131312020202121212121202020203131313120202020202121212020202020212121 (by decide +kernel)

private def b48_42 : Batch 48 :=
  batch 48 [0xaeaaeaaeaaea, 0xaeaaebaeaaea, 0xaeabeaafaaea, 0xaeabebafaaea, 0xaebaeaaebaea, 0xaebaebaebaea, 0xaebbeaafbaea, 0xaebbebafbaea]
    0x30302121212121212020203131313131303021212121212120202031313131313030303021212121202020202031313130303030212121212020202020313131 (by decide +kernel)

private def b48_43 : Batch 48 :=
  batch 48 [0xafaaeaaeabea, 0xafaaebaeabea, 0xafabeaafabea, 0xafabebafabea, 0xafbaeaaebbea, 0xafbaebaebbea, 0xafbbeaafbbea, 0xafbbebafbbea]
    0x30302121212121212020203131313131303021212121212120202031313131312020202121212121202020203131313130303030212121212020202020313131 (by decide +kernel)

private def b48_44 : Batch 48 :=
  batch 48 [0xbaaababaaaba, 0xbaaabbbaaaba, 0xbaabbabbaaba, 0xbaabbbbbaaba, 0xbabababababa, 0xbababbbababa, 0xbabbbabbbaba, 0xbabbbbbbbaba]
    0x20202021212121212020202121212121303030302121212120202020202121213030302121212121202020203131313130303030212121212020202020212121 (by decide +kernel)

private def b48_45 : Batch 48 :=
  batch 48 [0xbbaababaabba, 0xbbaabbbaabba, 0xbbabbabbabba, 0xbbabbbbbabba, 0xbbbabababbba, 0xbbbabbbabbba, 0xbbbbbabbbbba, 0xbbbbbbbbbbba]
    0x20212121212121212020313131313131202020212121212120202021212121213030302121212121202020203131313120202021212121212020202031313131 (by decide +kernel)

private def b48_46 : Batch 48 :=
  batch 48 [0xbeaafabeaafa, 0xbeaafbbeaafa, 0xbeabfabfaafa, 0xbeabfbbfaafa, 0xbebafabebafa, 0xbebafbbebafa, 0xbebbfabfbafa, 0xbebbfbbfbafa]
    0x30302121212121212020203131313131303021212121212120202031313131313030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_47 : Batch 48 :=
  batch 48 [0xbfaafabeabfa, 0xbfaafbbeabfa, 0xbfabfabfabfa, 0xbfabfbbfabfa, 0xbfbafabebbfa, 0xbfbafbbebbfa, 0xbfbbfabfbbfa, 0xbfbbfbbfbbfa]
    0x20212121212121212020313131313131303021212121212120202021212121213030302121212121202020203131313120202021212121212020202031212121 (by decide +kernel)

private def b48_48 : Batch 48 :=
  batch 48 [0xca6ca6ca6ca6, 0xca6ca7ca6ca6, 0xca6da6cb6ca6, 0xca6da7cb6ca6, 0xca7ca6ca7ca6, 0xca7ca7ca7ca6, 0xca7da6cb7ca6, 0xca7da7cb7ca6]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_49 : Batch 48 :=
  batch 48 [0xcb6ca6ca6da6, 0xcb6ca7ca6da6, 0xcb6da6cb6da6, 0xcb6da7cb6da6, 0xcb7ca6ca7da6, 0xcb7ca7ca7da6, 0xcb7da6cb7da6, 0xcb7da7cb7da6]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_50 : Batch 48 :=
  batch 48 [0xce6ce6ce6ce6, 0xce6ce7ce6ce6, 0xce6de6cf6ce6, 0xce6de7cf6ce6, 0xce7ce6ce7ce6, 0xce7ce7ce7ce6, 0xce7de6cf7ce6, 0xce7de7cf7ce6]
    0x30302121212121212020202121212121303021212121212120202031313131312020202121212121202020203131313130303030212121212020202020212121 (by decide +kernel)

private def b48_51 : Batch 48 :=
  batch 48 [0xcf6ce6ce6de6, 0xcf6ce7ce6de6, 0xcf6de6cf6de6, 0xcf6de7cf6de6, 0xcf7ce6ce7de6, 0xcf7ce7ce7de6, 0xcf7de6cf7de6, 0xcf7de7cf7de6]
    0x30212121212121212020203131313131303021212121212120202031313131313030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_52 : Batch 48 :=
  batch 48 [0xda6cb6da6cb6, 0xda6cb7da6cb6, 0xda6db6db6cb6, 0xda6db7db6cb6, 0xda7cb6da7cb6, 0xda7cb7da7cb6, 0xda7db6db7cb6, 0xda7db7db7cb6]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_53 : Batch 48 :=
  batch 48 [0xdb6cb6da6db6, 0xdb6cb7da6db6, 0xdb6db6db6db6, 0xdb6db7db6db6, 0xdb7cb6da7db6, 0xdb7cb7da7db6, 0xdb7db6db7db6, 0xdb7db7db7db6]
    0x30303021212121212020202031313131303030212121212120202020313131313030303030212121202020202020313130303030302121212020202020203131 (by decide +kernel)

private def b48_54 : Batch 48 :=
  batch 48 [0xde6cf6de6cf6, 0xde6cf7de6cf6, 0xde6df6df6cf6, 0xde6df7df6cf6, 0xde7cf6de7cf6, 0xde7cf7de7cf6, 0xde7df6df7cf6, 0xde7df7df7cf6]
    0x20212121212121212020313131313131303021212121212120202021212121213030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_55 : Batch 48 :=
  batch 48 [0xdf6cf6de6df6, 0xdf6cf7de6df6, 0xdf6df6df6df6, 0xdf6df7df6df6, 0xdf7cf6de7df6, 0xdf7cf7de7df6, 0xdf7df6df7df6, 0xdf7df7df7df6]
    0x30212121212121212020313131313131202121212121212120203131313131313030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_56 : Batch 48 :=
  batch 48 [0xeaeeaeeaeeae, 0xeaeeafeaeeae, 0xeaefaeebeeae, 0xeaefafebeeae, 0xeafeaeeafeae, 0xeafeafeafeae, 0xeaffaeebfeae, 0xeaffafebfeae]
    0x20302121212121212020202121212121303021212121212120202031313131312020202121212121202020203131313130303030212121212020202020212121 (by decide +kernel)

private def b48_57 : Batch 48 :=
  batch 48 [0xebeeaeeaefae, 0xebeeafeaefae, 0xebefaeebefae, 0xebefafebefae, 0xebfeaeeaffae, 0xebfeafeaffae, 0xebffaeebffae, 0xebffafebffae]
    0x30212121212121212020313131313131303021212121212120202031313131313030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_58 : Batch 48 :=
  batch 48 [0xeeeeeeeeeeee, 0xeeeeefeeeeee, 0xeeefeeefeeee, 0xeeefefefeeee, 0xeefeeeeefeee, 0xeefeefeefeee, 0xeeffeeeffeee, 0xeeffefeffeee]
    0x30302121212121212020202121212121303021212121212120202031313131312020202121212121202020212121212130303030212121212020202020212121 (by decide +kernel)

private def b48_59 : Batch 48 :=
  batch 48 [0xefeeeeeeefee, 0xefeeefeeefee, 0xefefeeefefee, 0xefefefefefee, 0xeffeeeeeffee, 0xeffeefeeffee, 0xefffeeefffee, 0xefffefefffee]
    0x20212121212121212020313131313131303021212121212120202031313131312021212121212121202031313131313120202021212121212020202121212121 (by decide +kernel)

private def b48_60 : Batch 48 :=
  batch 48 [0xfaeebefaeebe, 0xfaeebffaeebe, 0xfaefbefbeebe, 0xfaefbffbeebe, 0xfafebefafebe, 0xfafebffafebe, 0xfaffbefbfebe, 0xfaffbffbfebe]
    0x30212121212121212020313131313131303021212121212120202021212121213030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_61 : Batch 48 :=
  batch 48 [0xfbeebefaefbe, 0xfbeebffaefbe, 0xfbefbefbefbe, 0xfbefbffbefbe, 0xfbfebefaffbe, 0xfbfebffaffbe, 0xfbffbefbffbe, 0xfbffbffbffbe]
    0x30212121212121212020313131313131302121212121212120203131313131313030302121212121202020203131313130303021212121212020202031313131 (by decide +kernel)

private def b48_62 : Batch 48 :=
  batch 48 [0xfeeefefeeefe, 0xfeeefffeeefe, 0xfeeffeffeefe, 0xfeefffffeefe, 0xfefefefefefe, 0xfefefffefefe, 0xfefffefffefe, 0xfefffffffefe]
    0x20212121212121212021212121212121303021212121212120202021212121213021212121212121202031313131313130302121212121212020202121212121 (by decide +kernel)

private def b48_63 : Batch 48 :=
  batch 48 [0xffeefefeeffe, 0xffeefffeeffe, 0xffeffeffeffe, 0xffefffffeffe, 0xfffefefefffe, 0xfffefffefffe, 0xfffffefffffe, 0xfffffffffffe]
    0x21212121212121213131313131313131202121212121212120212121212121213021212121212121202031313131313120212121212121212020313131313131 (by decide +kernel)

private theorem order48 (A B : Finset (ZMod 48)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b48_0, b48_1, b48_2, b48_3, b48_4, b48_5, b48_6, b48_7,
    b48_8, b48_9, b48_10, b48_11, b48_12, b48_13, b48_14, b48_15,
    b48_16, b48_17, b48_18, b48_19, b48_20, b48_21, b48_22, b48_23,
    b48_24, b48_25, b48_26, b48_27, b48_28, b48_29, b48_30, b48_31,
    b48_32, b48_33, b48_34, b48_35, b48_36, b48_37, b48_38, b48_39,
    b48_40, b48_41, b48_42, b48_43, b48_44, b48_45, b48_46, b48_47,
    b48_48, b48_49, b48_50, b48_51, b48_52, b48_53, b48_54, b48_55,
    b48_56, b48_57, b48_58, b48_59, b48_60, b48_61, b48_62, b48_63] (by decide +kernel) A B

private def b49_0 : Batch 49 :=
  batch 49 [0x0, 0x40810204080, 0x1fbf7efdfbf7e, 0x1fffffffffffe]
    0xf0f0e0e (by decide +kernel)

private theorem order49 (A B : Finset (ZMod 49)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b49_0] (by decide +kernel) A B

private def b50_0 : Batch 50 :=
  batch 50 [0x0, 0x2000000, 0x10040100400, 0x10042100400, 0x200800008020, 0x200802008020, 0x210840108420, 0x210842108420]
    0x1414151514143333141414151414141514141415141414153232323214141414 (by decide +kernel)

private def b50_1 : Batch 50 :=
  batch 50 [0x1545515455154, 0x1545517455154, 0x1555555555554, 0x1555557555554, 0x1745d1545d174, 0x1745d1745d174, 0x1755d5555d574, 0x1755d5755d574]
    0x1415151514151515141415151414151514151515141515151414151514141515 (by decide +kernel)

private def b50_2 : Batch 50 :=
  batch 50 [0x28aa2a8aa2a8a, 0x28aa2aaaa2a8a, 0x28ba2e8ba2e8a, 0x28ba2eaba2e8a, 0x2aaaaa8aaaaaa, 0x2aaaaaaaaaaaa, 0x2abaae8baaeaa, 0x2abaaeabaaeaa]
    0x1414151514141515141414151414141514141515141415151414141514141415 (by decide +kernel)

private def b50_3 : Batch 50 :=
  batch 50 [0x3def7bdef7bde, 0x3def7bfef7bde, 0x3dff7fdff7fde, 0x3dff7ffff7fde, 0x3feffbdeffbfe, 0x3feffbfeffbfe, 0x3fffffdfffffe, 0x3fffffffffffe]
    0x1515151533333333141515151415151514151515141515153232151514141515 (by decide +kernel)

private theorem order50 (A B : Finset (ZMod 50)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b50_0, b50_1, b50_2, b50_3] (by decide +kernel) A B

private def b51_0 : Batch 51 :=
  batch 51 [0x0, 0x400020000, 0x1249249249248, 0x1249649269248, 0x6db69b6d96db6, 0x6db6db6db6db6, 0x7fffbfffdfffe, 0x7fffffffffffe]
    0x7072323060706070607060722220606 (by decide +kernel)

private theorem order51 (A B : Finset (ZMod 51)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b51_0] (by decide +kernel) A B

private def b52_0 : Batch 52 :=
  batch 52 [0x0, 0x4000000, 0x8000002000, 0x8004002000, 0x1111111111110, 0x1111115111110, 0x1119111113110, 0x1119115113110]
    0x808090908080909080809090808090934343409080808353434343408080808 (by decide +kernel)

private def b52_1 : Batch 52 :=
  batch 52 [0x4444440444444, 0x4444444444444, 0x444c440446444, 0x444c444446444, 0x5555551555554, 0x5555555555554, 0x555d551557554, 0x555d555557554]
    0x809090908353535080909090835353534343409080808090808080908080809 (by decide +kernel)

private def b52_2 : Batch 52 :=
  batch 52 [0xaaa2aaaaa8aaa, 0xaaa2aaeaa8aaa, 0xaaaaaaaaaaaaa, 0xaaaaaaeaaaaaa, 0xbbb3bbbbb9bba, 0xbbb3bbfbb9bba, 0xbbbbbbbbbbbba, 0xbbbbbbfbbbbba]
    0x809090908090909080909090835353534343409080808093434340908080809 (by decide +kernel)

private def b52_3 : Batch 52 :=
  batch 52 [0xeee6eeaeeceee, 0xeee6eeeeeceee, 0xeeeeeeaeeeeee, 0xeeeeeeeeeeeee, 0xfff7ffbffdffe, 0xfff7fffffdffe, 0xffffffbfffffe, 0xffffffffffffe]
    0x909090935353535340909090835353508080909080809090808090908080909 (by decide +kernel)

private theorem order52 (A B : Finset (ZMod 52)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b52_0, b52_1, b52_2, b52_3] (by decide +kernel) A B

private def b53_0 : Batch 53 :=
  batch 53 [0x0, 0x1ffffffffffffe]
    0x0 (by decide +kernel)

private theorem order53 (A B : Finset (ZMod 53)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b53_0] (by decide +kernel) A B

private def b54_0 : Batch 54 :=
  batch 54 [0x0, 0x8000000, 0x1000040000, 0x1008040000, 0x200000000200, 0x200008000200, 0x201000040200, 0x201008040200]
    0x242424242525242424243737242424242425242424242425242424242425242424242425363636363636242424242424 (by decide +kernel)

private def b54_1 : Batch 54 :=
  batch 54 [0x1040041001040, 0x1040049001040, 0x1041041041040, 0x1041049041040, 0x1240041001240, 0x1240049001240, 0x1241041041240, 0x1241049041240]
    0x242424252525242424252525242424242525242424242525242424252525242424252525242424242525242424242525 (by decide +kernel)

private def b54_2 : Batch 54 :=
  batch 54 [0x8008200208008, 0x8008208208008, 0x8009200248008, 0x8009208248008, 0x8208200208208, 0x8208208208208, 0x8209200248208, 0x8209208248208]
    0x242424242525242424242525242424242425242424242425242424242525242424242525242424242425242424242425 (by decide +kernel)

private def b54_3 : Batch 54 :=
  batch 54 [0x9048241209048, 0x9048249209048, 0x9049241249048, 0x9049249249048, 0x9248241209248, 0x9248249209248, 0x9249241249248, 0x9249249249248]
    0x242425252525242437373737242424252525242424252525242424252525242424252525363636362525242424242525 (by decide +kernel)

private def b54_4 : Batch 54 :=
  batch 54 [0x14514514514514, 0x1451451c514514, 0x14515514554514, 0x1451551c554514, 0x14714514514714, 0x1471451c514714, 0x14715514554714, 0x1471551c554714]
    0x242424252525242424252525242424242525242424242525242424252525242424252525242424242525242424242525 (by decide +kernel)

private def b54_5 : Batch 54 :=
  batch 54 [0x15554555515554, 0x1555455d515554, 0x15555555555554, 0x1555555d555554, 0x15754555515754, 0x1575455d515754, 0x15755555555754, 0x1575555d555754]
    0x242525252525242525252525242425252525242425252525242525252525242525252525242425252525242425252525 (by decide +kernel)

private def b54_6 : Batch 54 :=
  batch 54 [0x1c51c71471c51c, 0x1c51c71c71c51c, 0x1c51d71475c51c, 0x1c51d71c75c51c, 0x1c71c71471c71c, 0x1c71c71c71c71c, 0x1c71d71475c71c, 0x1c71d71c75c71c]
    0x242424252525242424252525242424242525242424242525242424252525242424252525242424242525242424242525 (by decide +kernel)

private def b54_7 : Batch 54 :=
  batch 54 [0x1d55c75571d55c, 0x1d55c75d71d55c, 0x1d55d75575d55c, 0x1d55d75d75d55c, 0x1d75c75571d75c, 0x1d75c75d71d75c, 0x1d75d75575d75c, 0x1d75d75d75d75c]
    0x242525252525242525252525242425252525242425252525242525252525242525252525242425252525242425252525 (by decide +kernel)

private def b54_8 : Batch 54 :=
  batch 54 [0x228a28a28a28a2, 0x228a28aa8a28a2, 0x228a38a28e28a2, 0x228a38aa8e28a2, 0x22aa28a28a2aa2, 0x22aa28aa8a2aa2, 0x22aa38a28e2aa2, 0x22aa38aa8e2aa2]
    0x242424242525242424242525242424242425242424242425242424242525242424242525242424242425242424242425 (by decide +kernel)

private def b54_9 : Batch 54 :=
  batch 54 [0x238e28e38a38e2, 0x238e28eb8a38e2, 0x238e38e38e38e2, 0x238e38eb8e38e2, 0x23ae28e38a3ae2, 0x23ae28eb8a3ae2, 0x23ae38e38e3ae2, 0x23ae38eb8e3ae2]
    0x242425252525242425252525242424252525242424252525242425252525242425252525242424252525242424252525 (by decide +kernel)

private def b54_10 : Batch 54 :=
  batch 54 [0x2a8aaaa2aaa8aa, 0x2a8aaaaaaaa8aa, 0x2a8abaa2aea8aa, 0x2a8abaaaaea8aa, 0x2aaaaaa2aaaaaa, 0x2aaaaaaaaaaaaa, 0x2aaabaa2aeaaaa, 0x2aaabaaaaeaaaa]
    0x242424242525242424242525242424242425242424242425242424242525242424242525242424242425242424242425 (by decide +kernel)

private def b54_11 : Batch 54 :=
  batch 54 [0x2b8eaae3aab8ea, 0x2b8eaaebaab8ea, 0x2b8ebae3aeb8ea, 0x2b8ebaebaeb8ea, 0x2baeaae3aabaea, 0x2baeaaebaabaea, 0x2baebae3aebaea, 0x2baebaebaebaea]
    0x242425252525242425252525242424252525242424252525242425252525242425252525242424252525242424252525 (by decide +kernel)

private def b54_12 : Batch 54 :=
  batch 54 [0x36db6db6db6db6, 0x36db6dbedb6db6, 0x36db7db6df6db6, 0x36db7dbedf6db6, 0x36fb6db6db6fb6, 0x36fb6dbedb6fb6, 0x36fb7db6df6fb6, 0x36fb7dbedf6fb6]
    0x242425252525242437373737242424252525242424252525242424252525242424252525363636362525242424242525 (by decide +kernel)

private def b54_13 : Batch 54 :=
  batch 54 [0x37df6df7db7df6, 0x37df6dffdb7df6, 0x37df7df7df7df6, 0x37df7dffdf7df6, 0x37ff6df7db7ff6, 0x37ff6dffdb7ff6, 0x37ff7df7df7ff6, 0x37ff7dffdf7ff6]
    0x242525252525242525252525242425252525242425252525242525252525242525252525242425252525242425252525 (by decide +kernel)

private def b54_14 : Batch 54 :=
  batch 54 [0x3edbefb6fbedbe, 0x3edbefbefbedbe, 0x3edbffb6ffedbe, 0x3edbffbeffedbe, 0x3efbefb6fbefbe, 0x3efbefbefbefbe, 0x3efbffb6ffefbe, 0x3efbffbeffefbe]
    0x242425252525242425252525242424252525242424252525242425252525242425252525242424252525242424252525 (by decide +kernel)

private def b54_15 : Batch 54 :=
  batch 54 [0x3fdfeff7fbfdfe, 0x3fdfeffffbfdfe, 0x3fdffff7fffdfe, 0x3fdffffffffdfe, 0x3fffeff7fbfffe, 0x3fffeffffbfffe, 0x3ffffff7fffffe, 0x3ffffffffffffe]
    0x252525252525373737373737242525252525242525252525242525252525242525252525363625252525242425252525 (by decide +kernel)

private theorem order54 (A B : Finset (ZMod 54)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b54_0, b54_1, b54_2, b54_3, b54_4, b54_5, b54_6, b54_7,
    b54_8, b54_9, b54_10, b54_11, b54_12, b54_13, b54_14, b54_15] (by decide +kernel) A B

private def b55_0 : Batch 55 :=
  batch 55 [0x0, 0x100200400800, 0x4210842108420, 0x4310a42508c20, 0x7bcef5bdaf73de, 0x7bdef7bdef7bde, 0x7feffdffbff7fe, 0x7ffffffffffffe]
    0xb0b17170a0b0a0b0a0b0a0b16160a0a (by decide +kernel)

private theorem order55 (A B : Finset (ZMod 55)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b55_0] (by decide +kernel) A B

private def b56_0 : Batch 56 :=
  batch 56 [0x0, 0x10000000, 0x40000004000, 0x40010004000, 0x1010101010100, 0x1010111010100, 0x1050101014100, 0x1050111014100]
    0x101010101111101010101111101010101111101010101111383838383811101010101039383838383838101010101010 (by decide +kernel)

private def b56_1 : Batch 56 :=
  batch 56 [0x2000800200080, 0x2000810200080, 0x2040800204080, 0x2040810204080, 0x3010901210180, 0x3010911210180, 0x3050901214180, 0x3050911214180]
    0x383838111111101010101111101010101111101010101111383838111111101010103939383838383811101010101039 (by decide +kernel)

private def b56_2 : Batch 56 :=
  batch 56 [0x10101000101010, 0x10101010101010, 0x10141000105010, 0x10141010105010, 0x11111101111110, 0x11111111111110, 0x11151101115110, 0x11151111115110]
    0x101011111111101010393939101011111111101010393939383838383811101010101011101010101011101010101011 (by decide +kernel)

private def b56_3 : Batch 56 :=
  batch 56 [0x12101800301090, 0x12101810301090, 0x12141800305090, 0x12141810305090, 0x13111901311190, 0x13111911311190, 0x13151901315190, 0x13151911315190]
    0x101011111111101010393939101011111111101010393939383838111111101010103939383838383811101010101011 (by decide +kernel)

private def b56_4 : Batch 56 :=
  batch 56 [0x44404444440444, 0x44404454440444, 0x44444444444444, 0x44444454444444, 0x45414545450544, 0x45414555450544, 0x45454545454544, 0x45454555454544]
    0x101011111111101011111111101011111111101010393939383838383811101010101011383838383811101010101011 (by decide +kernel)

private def b56_5 : Batch 56 :=
  batch 56 [0x46404c446404c4, 0x46404c546404c4, 0x46444c446444c4, 0x46444c546444c4, 0x47414d456505c4, 0x47414d556505c4, 0x47454d456545c4, 0x47454d556545c4]
    0x101011111111101011111111101011111111101010393939383838111111101010103939383838381111101010101011 (by decide +kernel)

private def b56_6 : Batch 56 :=
  batch 56 [0x54505444541454, 0x54505454541454, 0x54545444545454, 0x54545454545454, 0x55515545551554, 0x55515555551554, 0x55555545555554, 0x55555555555554]
    0x101111111111103939393939383811111111101010393939101010101111101010101111101010101111101010101111 (by decide +kernel)

private def b56_7 : Batch 56 :=
  batch 56 [0x56505c447414d4, 0x56505c547414d4, 0x56545c447454d4, 0x56545c547454d4, 0x57515d457515d4, 0x57515d557515d4, 0x57555d457555d4, 0x57555d557555d4]
    0x101111111111103939393939383811111111101010393939383838111111101010101111101010101111101010101111 (by decide +kernel)

private def b56_8 : Batch 56 :=
  batch 56 [0xa8aaa2aa8aaa2a, 0xa8aaa2ba8aaa2a, 0xa8aea2aa8aea2a, 0xa8aea2ba8aea2a, 0xa9aba3ab8bab2a, 0xa9aba3bb8bab2a, 0xa9afa3ab8beb2a, 0xa9afa3bb8beb2a]
    0x101011111111101011111111101011111111101010393939383838111111101010103939383838383811101010101011 (by decide +kernel)

private def b56_9 : Batch 56 :=
  batch 56 [0xaaaaaaaaaaaaaa, 0xaaaaaabaaaaaaa, 0xaaaeaaaaaaeaaa, 0xaaaeaabaaaeaaa, 0xababababababaa, 0xabababbbababaa, 0xabafabababebaa, 0xabafabbbabebaa]
    0x101011111111101011111111101011111111101011111111383838111111101010103939383838383811101010101011 (by decide +kernel)

private def b56_10 : Batch 56 :=
  batch 56 [0xb8bab2aa9aba3a, 0xb8bab2ba9aba3a, 0xb8beb2aa9afa3a, 0xb8beb2ba9afa3a, 0xb9bbb3ab9bbb3a, 0xb9bbb3bb9bbb3a, 0xb9bfb3ab9bfb3a, 0xb9bfb3bb9bfb3a]
    0x101111111111101039393939383811111111101010393939383838111111101010101111101010101111101010101111 (by decide +kernel)

private def b56_11 : Batch 56 :=
  batch 56 [0xbababaaabababa, 0xbababababababa, 0xbabebaaabafaba, 0xbabebababafaba, 0xbbbbbbabbbbbba, 0xbbbbbbbbbbbbba, 0xbbbfbbabbbfbba, 0xbbbfbbbbbbfbba]
    0x101111111111103939393939101111111111103939393939383838111111101010101111101010101111101010101111 (by decide +kernel)

private def b56_12 : Batch 56 :=
  batch 56 [0xeceae6eeceae6e, 0xeceae6feceae6e, 0xeceee6eeceee6e, 0xeceee6feceee6e, 0xedebe7efcfaf6e, 0xedebe7ffcfaf6e, 0xedefe7efcfef6e, 0xedefe7ffcfef6e]
    0x101111111111103939393939383811111111101010393939383838111111101010101111383838111111101010101111 (by decide +kernel)

private def b56_13 : Batch 56 :=
  batch 56 [0xeeeaeeeeeeaeee, 0xeeeaeefeeeaeee, 0xeeeeeeeeeeeeee, 0xeeeeeefeeeeeee, 0xefebefefefafee, 0xefebefffefafee, 0xefefefefefefee, 0xefefefffefefee]
    0x101111111111101111111111101111111111103939393939383838111111101010101111383838111111101010101111 (by decide +kernel)

private def b56_14 : Batch 56 :=
  batch 56 [0xfcfaf6eedebe7e, 0xfcfaf6fedebe7e, 0xfcfef6eedefe7e, 0xfcfef6fedefe7e, 0xfdfbf7efdfbf7e, 0xfdfbf7ffdfbf7e, 0xfdfff7efdfff7e, 0xfdfff7ffdfff7e]
    0x381111111111103939393939383811111111101010393939101011111111101011111111101011111111101010393939 (by decide +kernel)

private def b56_15 : Batch 56 :=
  batch 56 [0xfefafeeefebefe, 0xfefafefefebefe, 0xfefefeeefefefe, 0xfefefefefefefe, 0xfffbffefffbffe, 0xfffbffffffbffe, 0xffffffeffffffe, 0xfffffffffffffe]
    0x111111111111393939393939381111111111103939393939101011111111101011111111101011111111101011111111 (by decide +kernel)

private theorem order56 (A B : Finset (ZMod 56)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b56_0, b56_1, b56_2, b56_3, b56_4, b56_5, b56_6, b56_7,
    b56_8, b56_9, b56_10, b56_11, b56_12, b56_13, b56_14, b56_15] (by decide +kernel) A B

private def b57_0 : Batch 57 :=
  batch 57 [0x0, 0x4000080000, 0x49249249249248, 0x4924d2492c9248, 0x1b6db2db6d36db6, 0x1b6db6db6db6db6, 0x1ffffbffff7fffe, 0x1fffffffffffffe]
    0x7072727060706070607060726260606 (by decide +kernel)

private theorem order57 (A B : Finset (ZMod 57)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b57_0] (by decide +kernel) A B

private def b58_0 : Batch 58 :=
  batch 58 [0x0, 0x20000000, 0x155555555555554, 0x155555575555554, 0x2aaaaaa8aaaaaaa, 0x2aaaaaaaaaaaaaa, 0x3ffffffdffffffe, 0x3fffffffffffffe]
    0x5053b3b04050405040504053a3a0404 (by decide +kernel)

private theorem order58 (A B : Finset (ZMod 58)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b58_0] (by decide +kernel) A B

private def b59_0 : Batch 59 :=
  batch 59 [0x0, 0x7fffffffffffffe]
    0x0 (by decide +kernel)

private theorem order59 (A B : Finset (ZMod 59)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b59_0] (by decide +kernel) A B

private def b60_0 : Batch 60 :=
  batch 60 [0x0, 0x40000000, 0x10000100000, 0x10040100000, 0x200000008000, 0x200040008000, 0x210000108000, 0x210040108000]
    0x3c3c3c3c3c3c3c3c1919282828282828282828193c3c3c3c3c3c3c3c19191818181818181818183d28282828282828282819282828282828282828193c3c3c3c3c3c3c3c3c3c18181818181818181818 (by decide +kernel)

private def b60_1 : Batch 60 :=
  batch 60 [0x1001001001000, 0x1001041001000, 0x1011001101000, 0x1011041101000, 0x1201001009000, 0x1201041009000, 0x1211001109000, 0x1211041109000]
    0x18181818181818191919181818181818183d1919181818181818181919191818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_2 : Batch 60 :=
  batch 60 [0x4000000000400, 0x4000040000400, 0x4010000100400, 0x4010040100400, 0x4200000008400, 0x4200040008400, 0x4210000108400, 0x4210040108400]
    0x2828282828281919191918181818181818183d3d3c3c3c3c3c3c3c3c19191818181818181818183d2828282828281919191918181818181818183d3d1818181818181818182918181818181818181829 (by decide +kernel)

private def b60_3 : Batch 60 :=
  batch 60 [0x5001001001400, 0x5001041001400, 0x5011001101400, 0x5011041101400, 0x5201001009400, 0x5201041009400, 0x5211001109400, 0x5211041109400]
    0x28282828282819191919181818181818183d1919181818181818181919191818181818181819191928282828282819191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_4 : Batch 60 :=
  batch 60 [0x40040000040040, 0x40040040040040, 0x40050000140040, 0x40050040140040, 0x40240000048040, 0x40240040048040, 0x40250000148040, 0x40250040148040]
    0x3c3c3c3c3c3c3c3c1919282828282828282828193c3c3c3c3c3c3c3c191918181818181818181819282828282828282828192828282828282828283d1818181818181818181918181818181818181819 (by decide +kernel)

private def b60_5 : Batch 60 :=
  batch 60 [0x41041001041040, 0x41041041041040, 0x41051001141040, 0x41051041141040, 0x41241001049040, 0x41241041049040, 0x41251001149040, 0x41251041149040]
    0x181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_6 : Batch 60 :=
  batch 60 [0x44040000040440, 0x44040040040440, 0x44050000140440, 0x44050040140440, 0x44240000048440, 0x44240040048440, 0x44250000148440, 0x44250040148440]
    0x2828282828281919191918181818181818183d3d3c3c3c3c3c3c3c3c1929181818181818181818192828282828281919191918181818181818183d3d1818181818181818181918181818181818181819 (by decide +kernel)

private def b60_7 : Batch 60 :=
  batch 60 [0x45041001041440, 0x45041041041440, 0x45051001141440, 0x45051041141440, 0x45241001049440, 0x45241041049440, 0x45251001149440, 0x45251041149440]
    0x181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_8 : Batch 60 :=
  batch 60 [0x80000802000020, 0x80000842000020, 0x80010802100020, 0x80010842100020, 0x80200802008020, 0x80200842008020, 0x80210802108020, 0x80210842108020]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c1919181818181818181818293c3c3c3c3c3c3c19191918181818181818183d3d3c3c3c3c3c3c3c3c191918181818181818181829 (by decide +kernel)

private def b60_9 : Batch 60 :=
  batch 60 [0x81001803001020, 0x81001843001020, 0x81011803101020, 0x81011843101020, 0x81201803009020, 0x81201843009020, 0x81211803109020, 0x81211843109020]
    0x2828282828281919191928282828282819191919181818181818182929291818181818181819191918181818181818191919181818181818183d3d3d1818181818181819191918181818181818292929 (by decide +kernel)

private def b60_10 : Batch 60 :=
  batch 60 [0x84000802000420, 0x84000842000420, 0x84010802100420, 0x84010842100420, 0x84200802008420, 0x84200842008420, 0x84210802108420, 0x84210842108420]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929293c3c3c3c3c3c1919191918181818181818183d3d1818181818181829292918181818181818183d3d (by decide +kernel)

private def b60_11 : Batch 60 :=
  batch 60 [0x85001803001420, 0x85001843001420, 0x85011803101420, 0x85011843101420, 0x85201803009420, 0x85201843009420, 0x85211803109420, 0x85211843109420]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929293c3c3c3c3c3c19191919181818181818183d3d3d18181818181818292929181818181818183d3d3d (by decide +kernel)

private def b60_12 : Batch 60 :=
  batch 60 [0xc0040802040060, 0xc0040842040060, 0xc0050802140060, 0xc0050842140060, 0xc0240802048060, 0xc0240842048060, 0xc0250802148060, 0xc0250842148060]
    0x282828282828191919192828282828283d3d3d3d3c3c3c3c3c3c3c3c19191818181818181818183d3c3c3c3c3c3c3c19191918181818181818183d3d3c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_13 : Batch 60 :=
  batch 60 [0xc1041803041060, 0xc1041843041060, 0xc1051803141060, 0xc1051843141060, 0xc1241803049060, 0xc1241843049060, 0xc1251803149060, 0xc1251843149060]
    0x181818181819191919192828282828283d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_14 : Batch 60 :=
  batch 60 [0xc4040802040460, 0xc4040842040460, 0xc4050802140460, 0xc4050842140460, 0xc4240802048460, 0xc4240842048460, 0xc4250802148460, 0xc4250842148460]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929293c3c3c3c3c3c1919191918181818181818183d3d1818181818181829292918181818181818183d3d (by decide +kernel)

private def b60_15 : Batch 60 :=
  batch 60 [0xc5041803041460, 0xc5041843041460, 0xc5051803141460, 0xc5051843141460, 0xc5241803049460, 0xc5241843049460, 0xc5251803149460, 0xc5251843149460]
    0x2828282819191919191918181818183d3d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_16 : Batch 60 :=
  batch 60 [0x110100110010110, 0x110100150010110, 0x110110110110110, 0x110110150110110, 0x110300110018110, 0x110300150018110, 0x110310110118110, 0x110310150118110]
    0x3c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818191918181818181818181919181818181818181819191818181818181818191918181818181818181919 (by decide +kernel)

private def b60_17 : Batch 60 :=
  batch 60 [0x111101111011110, 0x111101151011110, 0x111111111111110, 0x111111151111110, 0x111301111019110, 0x111301151019110, 0x111311111119110, 0x111311151119110]
    0x1818181919191919191918181819191919191919181818181818292929291818181818182929292918181819191919191919181818191919191919191818181818182929292918181818181829292929 (by decide +kernel)

private def b60_18 : Batch 60 :=
  batch 60 [0x114100110010510, 0x114100150010510, 0x114110110110510, 0x114110150110510, 0x114300110018510, 0x114300150018510, 0x114310110118510, 0x114310150118510]
    0x28282828282829292929181818181818181819193c3c3c3c3c3c3c3c29291818181818181818191928282828282819191919181818181818181819191818181818181818191918181818181818181919 (by decide +kernel)

private def b60_19 : Batch 60 :=
  batch 60 [0x115101111011510, 0x115101151011510, 0x115111111111510, 0x115111151111510, 0x115301111019510, 0x115301151019510, 0x115311111119510, 0x115311151119510]
    0x1818181919191919191918181819191919191919181818181818292929291818181818182929292918181819191919191919181818191919191919191818181818182929292918181818181829292929 (by decide +kernel)

private def b60_20 : Batch 60 :=
  batch 60 [0x150140110050150, 0x150140150050150, 0x150150110150150, 0x150150150150150, 0x150340110058150, 0x150340150058150, 0x150350110158150, 0x150350150158150]
    0x3c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818191918181818181818181919181818181818181819191818181818181818191918181818181818181919 (by decide +kernel)

private def b60_21 : Batch 60 :=
  batch 60 [0x151141111051150, 0x151141151051150, 0x151151111151150, 0x151151151151150, 0x151341111059150, 0x151341151059150, 0x151351111159150, 0x151351151159150]
    0x1818181919191919191918181819191919191919181818181819191919191818181818182929292918181819191919191919181818191919191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_22 : Batch 60 :=
  batch 60 [0x154140110050550, 0x154140150050550, 0x154150110150550, 0x154150150150550, 0x154340110058550, 0x154340150058550, 0x154350110158550, 0x154350150158550]
    0x3c3c3c3c3c3c2929292918181818181818292929181818181818181919191818181818181819191928282828282819191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_23 : Batch 60 :=
  batch 60 [0x155141111051550, 0x155141151051550, 0x155151111151550, 0x155151151151550, 0x155341111059550, 0x155341151059550, 0x155351111159550, 0x155351151159550]
    0x1818181919191919191918181819191919191919181818181819191919191818181818191919191918181819191919191919181818191919191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_24 : Batch 60 :=
  batch 60 [0x190100912010130, 0x190100952010130, 0x190110912110130, 0x190110952110130, 0x190300912018130, 0x190300952018130, 0x190310912118130, 0x190310952118130]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818191928282828282828191919181818181818181819193c3c3c3c3c3c3c3c292918181818181818181919 (by decide +kernel)

private def b60_25 : Batch 60 :=
  batch 60 [0x191101913011130, 0x191101953011130, 0x191111913111130, 0x191111953111130, 0x191301913019130, 0x191301953019130, 0x191311913119130, 0x191311953119130]
    0x1818181919191919191918181819191919191919181818181818292929291818181818182929292918181819191919191919181818191919191919191818181818182929292918181818181829292929 (by decide +kernel)

private def b60_26 : Batch 60 :=
  batch 60 [0x194100912010530, 0x194100952010530, 0x194110912110530, 0x194110952110530, 0x194300912018530, 0x194300952018530, 0x194310912118530, 0x194310952118530]
    0x2828282819191919191928282828283d1919191918181818181818292929181818181818182929293c3c3c3c3c3c19191919282828282828282819191818181818181819191918181818181818181919 (by decide +kernel)

private def b60_27 : Batch 60 :=
  batch 60 [0x195101913011530, 0x195101953011530, 0x195111913111530, 0x195111953111530, 0x195301913019530, 0x195301953019530, 0x195311913119530, 0x195311953119530]
    0x181818191919191919191818183d3d3d3d3d3d3d181818181818292929291818181818182929292918181819191919191919181818191919191919191818181818182929292918181818181829292929 (by decide +kernel)

private def b60_28 : Batch 60 :=
  batch 60 [0x1d0140912050170, 0x1d0140952050170, 0x1d0150912150170, 0x1d0150952150170, 0x1d0340912058170, 0x1d0340952058170, 0x1d0350912158170, 0x1d0350952158170]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818191928282828282828191919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181919 (by decide +kernel)

private def b60_29 : Batch 60 :=
  batch 60 [0x1d1141913051170, 0x1d1141953051170, 0x1d1151913151170, 0x1d1151953151170, 0x1d1341913059170, 0x1d1341953059170, 0x1d1351913159170, 0x1d1351953159170]
    0x1818181919191919191918181819191919191919181818181819191919191818181818182929292918181819191919191919181818191919191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_30 : Batch 60 :=
  batch 60 [0x1d4140912050570, 0x1d4140952050570, 0x1d4150912150570, 0x1d4150952150570, 0x1d4340912058570, 0x1d4340952058570, 0x1d4350912158570, 0x1d4350952158570]
    0x2828282829191919191928282828283d3d3d3d3d18181818181818191919181818181818181919193c3c3c3c3c3c19191919181818181818181919191818181818181829292918181818181818292929 (by decide +kernel)

private def b60_31 : Batch 60 :=
  batch 60 [0x1d5141913051570, 0x1d5141953051570, 0x1d5151913151570, 0x1d5151953151570, 0x1d5341913059570, 0x1d5341953059570, 0x1d5351913159570, 0x1d5351953159570]
    0x1818181919191919191918181819191919191919181818181819191919191818181818191919191918181819191919191919181818191919191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_32 : Batch 60 :=
  batch 60 [0x208008208200208, 0x208008248200208, 0x208018208300208, 0x208018248300208, 0x208208208208208, 0x208208248208208, 0x208218208308208, 0x208218248308208]
    0x3c3c3c3c3c3c3c3c1919282828282828282828193c3c3c3c3c3c3c3c1919181818181818181818193c3c3c3c3c3c3c3c1919282828282828282828193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_33 : Batch 60 :=
  batch 60 [0x209009209201208, 0x209009249201208, 0x209019209301208, 0x209019249301208, 0x209209209209208, 0x209209249209208, 0x209219209309208, 0x209219249309208]
    0x18181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818183d3d3d3d181818181829191919191818181818183d3d3d3d (by decide +kernel)

private def b60_34 : Batch 60 :=
  batch 60 [0x20c008208200608, 0x20c008248200608, 0x20c018208300608, 0x20c018248300608, 0x20c208208208608, 0x20c208248208608, 0x20c218208308608, 0x20c218248308608]
    0x2828282828281919191918181818181818183d3d3c3c3c3c3c3c3c3c1919181818181818181818192828282828281919191918181818181818183d193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_35 : Batch 60 :=
  batch 60 [0x20d009209201608, 0x20d009249201608, 0x20d019209301608, 0x20d019249301608, 0x20d209209209608, 0x20d209249209608, 0x20d219209309608, 0x20d219249309608]
    0x18181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_36 : Batch 60 :=
  batch 60 [0x248048208240248, 0x248048248240248, 0x248058208340248, 0x248058248340248, 0x248248208248248, 0x248248248248248, 0x248258208348248, 0x248258248348248]
    0x1818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_37 : Batch 60 :=
  batch 60 [0x249049209241248, 0x249049249241248, 0x249059209341248, 0x249059249341248, 0x249249209249248, 0x249249249249248, 0x249259209349248, 0x249259249349248]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d (by decide +kernel)

private def b60_38 : Batch 60 :=
  batch 60 [0x24c048208240648, 0x24c048248240648, 0x24c058208340648, 0x24c058248340648, 0x24c248208248648, 0x24c248248248648, 0x24c258208348648, 0x24c258248348648]
    0x2828282828281919191918181818181818191919181818181818181919191818181818181819191918181818182819191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_39 : Batch 60 :=
  batch 60 [0x24d049209241648, 0x24d049249241648, 0x24d059209341648, 0x24d059249341648, 0x24d249209249648, 0x24d249249249648, 0x24d259209349648, 0x24d259249349648]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d (by decide +kernel)

private def b60_40 : Batch 60 :=
  batch 60 [0x288008a0a200228, 0x288008a4a200228, 0x288018a0a300228, 0x288018a4a300228, 0x288208a0a208228, 0x288208a4a208228, 0x288218a0a308228, 0x288218a4a308228]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c1919181818181818181818193c3c3c3c3c3c3c19191918181818181818183d3d3c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_41 : Batch 60 :=
  batch 60 [0x289009a0b201228, 0x289009a4b201228, 0x289019a0b301228, 0x289019a4b301228, 0x289209a0b209228, 0x289209a4b209228, 0x289219a0b309228, 0x289219a4b309228]
    0x18181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818183d3d3d3d181818181819191919191818181818183d3d3d3d (by decide +kernel)

private def b60_42 : Batch 60 :=
  batch 60 [0x28c008a0a200628, 0x28c008a4a200628, 0x28c018a0a300628, 0x28c018a4a300628, 0x28c208a0a208628, 0x28c208a4a208628, 0x28c218a0a308628, 0x28c218a4a308628]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929293c3c3c3c3c3c1919191918181818181818183d3d1818181818181829292918181818181818183d3d (by decide +kernel)

private def b60_43 : Batch 60 :=
  batch 60 [0x28d009a0b201628, 0x28d009a4b201628, 0x28d019a0b301628, 0x28d019a4b301628, 0x28d209a0b209628, 0x28d209a4b209628, 0x28d219a0b309628, 0x28d219a4b309628]
    0x2828282819191919191918181818183d3d3d3d3d1818181818191919191918181818183d3d3d3d3d181818181819191919191818181818183d3d3d3d181818181829292929291818181818183d3d3d3d (by decide +kernel)

private def b60_44 : Batch 60 :=
  batch 60 [0x2c8048a0a240268, 0x2c8048a4a240268, 0x2c8058a0a340268, 0x2c8058a4a340268, 0x2c8248a0a248268, 0x2c8248a4a248268, 0x2c8258a0a348268, 0x2c8258a4a348268]
    0x2828282828281919191928282828282819191919181818181818181919191818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_45 : Batch 60 :=
  batch 60 [0x2c9049a0b241268, 0x2c9049a4b241268, 0x2c9059a0b341268, 0x2c9059a4b341268, 0x2c9249a0b249268, 0x2c9249a4b249268, 0x2c9259a0b349268, 0x2c9259a4b349268]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d (by decide +kernel)

private def b60_46 : Batch 60 :=
  batch 60 [0x2cc048a0a240668, 0x2cc048a4a240668, 0x2cc058a0a340668, 0x2cc058a4a340668, 0x2cc248a0a248668, 0x2cc248a4a248668, 0x2cc258a0a348668, 0x2cc258a4a348668]
    0x2828282819191919191918181818183d3d3d3d3d181818181818181919191818181818181819191918181818183c19191919181818181818181919191818181818181819191918181818181818292929 (by decide +kernel)

private def b60_47 : Batch 60 :=
  batch 60 [0x2cd049a0b241668, 0x2cd049a4b241668, 0x2cd059a0b341668, 0x2cd059a4b341668, 0x2cd249a0b249668, 0x2cd249a4b249668, 0x2cd259a0b349668, 0x2cd259a4b349668]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d3c3c3c3c3c19191919191818181818183d3d3d3d (by decide +kernel)

private def b60_48 : Batch 60 :=
  batch 60 [0x318108318210318, 0x318108358210318, 0x318118318310318, 0x318118358310318, 0x318308318218318, 0x318308358218318, 0x318318318318318, 0x318318358318318]
    0x3c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181919 (by decide +kernel)

private def b60_49 : Batch 60 :=
  batch 60 [0x319109319211318, 0x319109359211318, 0x319119319311318, 0x319119359311318, 0x319309319219318, 0x319309359219318, 0x319319319319318, 0x319319359319318]
    0x1818181919191919191918181819191919191919181818181829292929291818181818191919191918181819191919191919181818191919191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_50 : Batch 60 :=
  batch 60 [0x31c108318210718, 0x31c108358210718, 0x31c118318310718, 0x31c118358310718, 0x31c308318218718, 0x31c308358218718, 0x31c318318318718, 0x31c318358318718]
    0x28282828282819191919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818191928282828282819191919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181919 (by decide +kernel)

private def b60_51 : Batch 60 :=
  batch 60 [0x31d109319211718, 0x31d109359211718, 0x31d119319311718, 0x31d119359311718, 0x31d309319219718, 0x31d309359219718, 0x31d319319319718, 0x31d319359319718]
    0x1818181919191919191918181819191919191919181818181829292929291818181818292929292918181819191919191919181818191919191919191818181818191919191918181818182929292929 (by decide +kernel)

private def b60_52 : Batch 60 :=
  batch 60 [0x358148318250358, 0x358148358250358, 0x358158318350358, 0x358158358350358, 0x358348318258358, 0x358348358258358, 0x358358318358358, 0x358358358358358]
    0x1818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919181818181818181919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_53 : Batch 60 :=
  batch 60 [0x359149319251358, 0x359149359251358, 0x359159319351358, 0x359159359351358, 0x359349319259358, 0x359349359259358, 0x359359319359358, 0x359359359359358]
    0x181819191919191919191818181919191919191918181919191919191919181818183d3d3d3d3d3d18181819191919191919181818191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_54 : Batch 60 :=
  batch 60 [0x35c148318250758, 0x35c148358250758, 0x35c158318350758, 0x35c158358350758, 0x35c348318258758, 0x35c348358258758, 0x35c358318358758, 0x35c358358358758]
    0x2828282828281919191928282828282819191919181818181818181919191818181818181819191918181818182819191919181818181818191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_55 : Batch 60 :=
  batch 60 [0x35d149319251758, 0x35d149359251758, 0x35d159319351758, 0x35d159359351758, 0x35d349319259758, 0x35d349359259758, 0x35d359319359758, 0x35d359359359758]
    0x18181919191919191919181818193d191919191918181919191919191919181818183d3d3d3d3d3d1818181919191919191918181819191919191919181818183c191919191918181818182929292929 (by decide +kernel)

private def b60_56 : Batch 60 :=
  batch 60 [0x398108b1a210338, 0x398108b5a210338, 0x398118b1a310338, 0x398118b5a310338, 0x398308b1a218338, 0x398308b5a218338, 0x398318b1a318338, 0x398318b5a318338]
    0x3c3c3c3c3c19191919191818181818283d3d3d3d3c3c3c3c3c3c19191919181818181818181919193c3c3c3c3c3c191919191818181818183d3d3d3d3c3c3c3c3c3c19191919181818181818183d3d3d (by decide +kernel)

private def b60_57 : Batch 60 :=
  batch 60 [0x399109b1b211338, 0x399109b5b211338, 0x399119b1b311338, 0x399119b5b311338, 0x399309b1b219338, 0x399309b5b219338, 0x399319b1b319338, 0x399319b5b319338]
    0x1818181919191919191918181819191919191919181818181829292929291818181818292929292918181819191919191919181818191919191919191818181818292929292918181818182929292929 (by decide +kernel)

private def b60_58 : Batch 60 :=
  batch 60 [0x39c108b1a210738, 0x39c108b5a210738, 0x39c118b1a310738, 0x39c118b5a310738, 0x39c308b1a218738, 0x39c308b5a218738, 0x39c318b1a318738, 0x39c318b5a318738]
    0x2828282819191919191928282828283d3d3d3d3d3c3c3c3c3c3c292929291818181818182929292918181818181919191919282828282828191919193c3c3c3c3c3c19191919181818181818183d3d3d (by decide +kernel)

private def b60_59 : Batch 60 :=
  batch 60 [0x39d109b1b211738, 0x39d109b5b211738, 0x39d119b1b311738, 0x39d119b5b311738, 0x39d309b1b219738, 0x39d309b5b219738, 0x39d319b1b319738, 0x39d319b5b319738]
    0x181818191919191919191818183d3d3d3d3d3d3d181818181819191919191818181818191919191918181819191919191919181818191919191919191818181818292929292918181818182929292929 (by decide +kernel)

private def b60_60 : Batch 60 :=
  batch 60 [0x3d8148b1a250378, 0x3d8148b5a250378, 0x3d8158b1a350378, 0x3d8158b5a350378, 0x3d8348b1a258378, 0x3d8348b5a258378, 0x3d8358b1a358378, 0x3d8358b5a358378]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c1919191918181818181819191919181818181818191919191818181818181919191918181818183c1919191918181818181819191919 (by decide +kernel)

private def b60_61 : Batch 60 :=
  batch 60 [0x3d9149b1b251378, 0x3d9149b5b251378, 0x3d9159b1b351378, 0x3d9159b5b351378, 0x3d9349b1b259378, 0x3d9349b5b259378, 0x3d9359b1b359378, 0x3d9359b5b359378]
    0x181819191919191919191818183d3d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181819191919191919181818191919191919191818181818191919191918181818182929292929 (by decide +kernel)

private def b60_62 : Batch 60 :=
  batch 60 [0x3dc148b1a250778, 0x3dc148b5a250778, 0x3dc158b1a350778, 0x3dc158b5a350778, 0x3dc348b1a258778, 0x3dc348b5a258778, 0x3dc358b1a358778, 0x3dc358b5a358778]
    0x2828282819191919191918181818183d3d3d3d3d3c3c3c3c3c19191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_63 : Batch 60 :=
  batch 60 [0x3dd149b1b251778, 0x3dd149b5b251778, 0x3dd159b1b351778, 0x3dd159b5b351778, 0x3dd349b1b259778, 0x3dd349b5b259778, 0x3dd359b1b359778, 0x3dd359b5b359778]
    0x181819191919191919191818183d191919191919181819191919191919191818183d3d3d3d3d3d3d18181819191919191919181818191919191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_64 : Batch 60 :=
  batch 60 [0x400404404404004, 0x400404444404004, 0x400414404504004, 0x400414444504004, 0x40060440440c004, 0x40060444440c004, 0x40061440450c004, 0x40061444450c004]
    0x3c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818181918181818181818181919181818181818181819191818181818181818181918181818181818181819 (by decide +kernel)

private def b60_65 : Batch 60 :=
  batch 60 [0x401405405405004, 0x401405445405004, 0x401415405505004, 0x401415445505004, 0x40160540540d004, 0x40160544540d004, 0x40161540550d004, 0x40161544550d004]
    0x1818181818191919191918181818181919191919181818181818191919191818181818182929292918181818181919191919181818181819191919191818181818181919191918181818181829292929 (by decide +kernel)

private def b60_66 : Batch 60 :=
  batch 60 [0x404404404404404, 0x404404444404404, 0x404414404504404, 0x404414444504404, 0x40460440440c404, 0x40460444440c404, 0x40461440450c404, 0x40461444450c404]
    0x2828282828281919191918181818181818183d3d3c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919181818181818181819191818181818181818181918181818181818181819 (by decide +kernel)

private def b60_67 : Batch 60 :=
  batch 60 [0x405405405405404, 0x405405445405404, 0x405415405505404, 0x405415445505404, 0x40560540540d404, 0x40560544540d404, 0x40561540550d404, 0x40561544550d404]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_68 : Batch 60 :=
  batch 60 [0x440444404444044, 0x440444444444044, 0x440454404544044, 0x440454444544044, 0x44064440444c044, 0x44064444444c044, 0x44065440454c044, 0x44065444454c044]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919282828282828191919191818181818181818181918181818181818181819 (by decide +kernel)

private def b60_69 : Batch 60 :=
  batch 60 [0x441445405445044, 0x441445445445044, 0x441455405545044, 0x441455445545044, 0x44164540544d044, 0x44164544544d044, 0x44165540554d044, 0x44165544554d044]
    0x1818181818191919191918181818181919191919181818181819191919191818181818182929292918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_70 : Batch 60 :=
  batch 60 [0x444444404444444, 0x444444444444444, 0x444454404544444, 0x444454444544444, 0x44464440444c444, 0x44464444444c444, 0x44465440454c444, 0x44465444454c444]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919282828282828191919191818181818181818181918181818181818181819 (by decide +kernel)

private def b60_71 : Batch 60 :=
  batch 60 [0x445445405445444, 0x445445445445444, 0x445455405545444, 0x445455445545444, 0x44564540544d444, 0x44564544544d444, 0x44565540554d444, 0x44565544554d444]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_72 : Batch 60 :=
  batch 60 [0x480404c06404024, 0x480404c46404024, 0x480414c06504024, 0x480414c46504024, 0x480604c0640c024, 0x480604c4640c024, 0x480614c0650c024, 0x480614c4650c024]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c2929181818181818181818293c3c3c3c3c3c3c191919181818181818181819193c3c3c3c3c3c3c3c292918181818181818181819 (by decide +kernel)

private def b60_73 : Batch 60 :=
  batch 60 [0x481405c07405024, 0x481405c47405024, 0x481415c07505024, 0x481415c47505024, 0x481605c0740d024, 0x481605c4740d024, 0x481615c0750d024, 0x481615c4750d024]
    0x1818181818191919191918181818181919191919181818181818291919191818181818182929292918181818181919191919181818181819191919191818181818181919191918181818181829292929 (by decide +kernel)

private def b60_74 : Batch 60 :=
  batch 60 [0x484404c06404424, 0x484404c46404424, 0x484414c06504424, 0x484414c46504424, 0x484604c0640c424, 0x484604c4640c424, 0x484614c0650c424, 0x484614c4650c424]
    0x2828282819191919191918181818183d1919191918181818181818292929181818181818182929293c3c3c3c3c3c19191919181818181818181819191818181818181829292918181818181818181919 (by decide +kernel)

private def b60_75 : Batch 60 :=
  batch 60 [0x485405c07405424, 0x485405c47405424, 0x485415c07505424, 0x485415c47505424, 0x485605c0740d424, 0x485605c4740d424, 0x485615c0750d424, 0x485615c4750d424]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_76 : Batch 60 :=
  batch 60 [0x4c0444c06444064, 0x4c0444c46444064, 0x4c0454c06544064, 0x4c0454c46544064, 0x4c0644c0644c064, 0x4c0644c4644c064, 0x4c0654c0654c064, 0x4c0654c4654c064]
    0x28282828281919191919282828282819191919193c3c3c3c3c3c3c3c29291818181818181818181928282828282819191919282828282828191919193c3c3c3c3c3c3c3c292918181818181818181829 (by decide +kernel)

private def b60_77 : Batch 60 :=
  batch 60 [0x4c1445c07445064, 0x4c1445c47445064, 0x4c1455c07545064, 0x4c1455c47545064, 0x4c1645c0744d064, 0x4c1645c4744d064, 0x4c1655c0754d064, 0x4c1655c4754d064]
    0x1818181818191919191918181818181919191919181818181819191919191818181818182929292918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_78 : Batch 60 :=
  batch 60 [0x4c4444c06444464, 0x4c4444c46444464, 0x4c4454c06544464, 0x4c4454c46544464, 0x4c4644c0644c464, 0x4c4644c4644c464, 0x4c4654c0654c464, 0x4c4654c4654c464]
    0x2828282819191919191928282828283d3d3d3d3d181818181818182929291818181818181829292918181818181819191919282828282828191919191818181818181829292918181818181818183d3d (by decide +kernel)

private def b60_79 : Batch 60 :=
  batch 60 [0x4c5445c07445464, 0x4c5445c47445464, 0x4c5455c07545464, 0x4c5455c47545464, 0x4c5645c0744d464, 0x4c5645c4744d464, 0x4c5655c0754d464, 0x4c5655c4754d464]
    0x2828282819191919191918181818183d3d3d3d3d181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_80 : Batch 60 :=
  batch 60 [0x510504514414114, 0x510504554414114, 0x510514514514114, 0x510514554514114, 0x51070451441c114, 0x51070455441c114, 0x51071451451c114, 0x51071455451c114]
    0x3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_81 : Batch 60 :=
  batch 60 [0x511505515415114, 0x511505555415114, 0x511515515515114, 0x511515555515114, 0x51170551541d114, 0x51170555541d114, 0x51171551551d114, 0x51171555551d114]
    0x18181819191919191919181818191919191919193c3c3c3c3c19191919191818181818182929292918181819191919191919181818191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_82 : Batch 60 :=
  batch 60 [0x514504514414514, 0x514504554414514, 0x514514514514514, 0x514514554514514, 0x51470451441c514, 0x51470455441c514, 0x51471451451c514, 0x51471455451c514]
    0x3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_83 : Batch 60 :=
  batch 60 [0x515505515415514, 0x515505555415514, 0x515515515515514, 0x515515555515514, 0x51570551541d514, 0x51570555541d514, 0x51571551551d514, 0x51571555551d514]
    0x18181819191919191919181818191919191919193c3c3c3c2929292929291818181829292929292918181819191919191919181818191919191919193c3c3c3c29292929292918181818292929292929 (by decide +kernel)

private def b60_84 : Batch 60 :=
  batch 60 [0x550544514454154, 0x550544554454154, 0x550554514554154, 0x550554554554154, 0x55074451445c154, 0x55074455445c154, 0x55075451455c154, 0x55075455455c154]
    0x1818181818191919191918181818181919191919181818181819191919191818181818182929292918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_85 : Batch 60 :=
  batch 60 [0x551545515455154, 0x551545555455154, 0x551555515555154, 0x551555555555154, 0x55174551545d154, 0x55174555545d154, 0x55175551555d154, 0x55175555555d154]
    0x28282819191919191919282828191919191919193c3c3c3c3c19191919191818181818182929292928282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_86 : Batch 60 :=
  batch 60 [0x554544514454554, 0x554544554454554, 0x554554514554554, 0x554554554554554, 0x55474451445c554, 0x55474455445c554, 0x55475451455c554, 0x55475455455c554]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_87 : Batch 60 :=
  batch 60 [0x555545515455554, 0x555545555455554, 0x555555515555554, 0x555555555555554, 0x55574551545d554, 0x55574555545d554, 0x55575551555d554, 0x55575555555d554]
    0x1819191919191919191918183d3d3d3d3d3d3d3d18181818292929292929181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_88 : Batch 60 :=
  batch 60 [0x590504d16414134, 0x590504d56414134, 0x590514d16514134, 0x590514d56514134, 0x590704d1641c134, 0x590704d5641c134, 0x590714d1651c134, 0x590714d5651c134]
    0x181818181819191919192828282828283d3d3d3d3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_89 : Batch 60 :=
  batch 60 [0x591505d17415134, 0x591505d57415134, 0x591515d17515134, 0x591515d57515134, 0x591705d1741d134, 0x591705d5741d134, 0x591715d1751d134, 0x591715d5751d134]
    0x18181819191919191919181818191919191919193c3c3c3c3c19191919191818181818182929292918181819191919191919181818191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_90 : Batch 60 :=
  batch 60 [0x594504d16414534, 0x594504d56414534, 0x594514d16514534, 0x594514d56514534, 0x594704d1641c534, 0x594704d5641c534, 0x594714d1651c534, 0x594714d5651c534]
    0x2828282819191919191918181818183d3d3d3d3d18181818183c29292929181818181818181919193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c2929292918181818181818181919 (by decide +kernel)

private def b60_91 : Batch 60 :=
  batch 60 [0x595505d17415534, 0x595505d57415534, 0x595515d17515534, 0x595515d57515534, 0x595705d1741d534, 0x595705d5741d534, 0x595715d1751d534, 0x595715d5751d534]
    0x18181819191919191919181818191919191919191818183c2929292929291818181829292929292918181819191919191919181818191919191919193c3c3c3c29292929292918181818292929292929 (by decide +kernel)

private def b60_92 : Batch 60 :=
  batch 60 [0x5d0544d16454174, 0x5d0544d56454174, 0x5d0554d16554174, 0x5d0554d56554174, 0x5d0744d1645c174, 0x5d0744d5645c174, 0x5d0754d1655c174, 0x5d0754d5655c174]
    0x2828282828191919191928282828281919191919181818181819191919191818181818182929292928282828281919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_93 : Batch 60 :=
  batch 60 [0x5d1545d17455174, 0x5d1545d57455174, 0x5d1555d17555174, 0x5d1555d57555174, 0x5d1745d1745d174, 0x5d1745d5745d174, 0x5d1755d1755d174, 0x5d1755d5755d174]
    0x28282819191919191919282828191919191919193c3c3c3c3c19191919191818181818182929292928282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_94 : Batch 60 :=
  batch 60 [0x5d4544d16454574, 0x5d4544d56454574, 0x5d4554d16554574, 0x5d4554d56554574, 0x5d4744d1645c574, 0x5d4744d5645c574, 0x5d4754d1655c574, 0x5d4754d5655c574]
    0x2828282819191919191928282828281919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_95 : Batch 60 :=
  batch 60 [0x5d5545d17455574, 0x5d5545d57455574, 0x5d5555d17555574, 0x5d5555d57555574, 0x5d5745d1745d574, 0x5d5745d5745d574, 0x5d5755d1755d574, 0x5d5755d5755d574]
    0x1819191919191919191918183d3d3d3d3d3d3d3d18181818292929292929181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_96 : Batch 60 :=
  batch 60 [0x60840c60c60420c, 0x60840c64c60420c, 0x60841c60c70420c, 0x60841c64c70420c, 0x60860c60c60c20c, 0x60860c64c60c20c, 0x60861c60c70c20c, 0x60861c64c70c20c]
    0x3c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c1919181818181818181818193c3c3c3c3c3c3c3c1919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_97 : Batch 60 :=
  batch 60 [0x60940d60d60520c, 0x60940d64d60520c, 0x60941d60d70520c, 0x60941d64d70520c, 0x60960d60d60d20c, 0x60960d64d60d20c, 0x60961d60d70d20c, 0x60961d64d70d20c]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_98 : Batch 60 :=
  batch 60 [0x60c40c60c60460c, 0x60c40c64c60460c, 0x60c41c60c70460c, 0x60c41c64c70460c, 0x60c60c60c60c60c, 0x60c60c64c60c60c, 0x60c61c60c70c60c, 0x60c61c64c70c60c]
    0x28282828282819191919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_99 : Batch 60 :=
  batch 60 [0x60d40d60d60560c, 0x60d40d64d60560c, 0x60d41d60d70560c, 0x60d41d64d70560c, 0x60d60d60d60d60c, 0x60d60d64d60d60c, 0x60d61d60d70d60c, 0x60d61d64d70d60c]
    0x1818181819191919191918181818191919191919181818181919191919191818181819191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_100 : Batch 60 :=
  batch 60 [0x64844c60c64424c, 0x64844c64c64424c, 0x64845c60c74424c, 0x64845c64c74424c, 0x64864c60c64c24c, 0x64864c64c64c24c, 0x64865c60c74c24c, 0x64865c64c74c24c]
    0x2828282828281919191928282828282819191919181818181818181919191818181818181819191918181818182819191919181818181828191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_101 : Batch 60 :=
  batch 60 [0x64944d60d64524c, 0x64944d64d64524c, 0x64945d60d74524c, 0x64945d64d74524c, 0x64964d60d64d24c, 0x64964d64d64d24c, 0x64965d60d74d24c, 0x64965d64d74d24c]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d181818183c191919191918181818183d3d3d3d3d181818183c191919191918181818181829292929 (by decide +kernel)

private def b60_102 : Batch 60 :=
  batch 60 [0x64c44c60c64464c, 0x64c44c64c64464c, 0x64c45c60c74464c, 0x64c45c64c74464c, 0x64c64c60c64c64c, 0x64c64c64c64c64c, 0x64c65c60c74c64c, 0x64c65c64c74c64c]
    0x2828282828281919191928282828282819191919181818181818181919191818181818181819191918181818182819191919181818181828191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_103 : Batch 60 :=
  batch 60 [0x64d44d60d64564c, 0x64d44d64d64564c, 0x64d45d60d74564c, 0x64d45d64d74564c, 0x64d64d60d64d64c, 0x64d64d64d64d64c, 0x64d65d60d74d64c, 0x64d65d64d74d64c]
    0x181819191919191919191818183d3d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d1818181818191919191918181818183d3d3d3d3d1818181818191919191918181818183d3d3d3d3d (by decide +kernel)

private def b60_104 : Batch 60 :=
  batch 60 [0x68840ce0e60422c, 0x68840ce4e60422c, 0x68841ce0e70422c, 0x68841ce4e70422c, 0x68860ce0e60c22c, 0x68860ce4e60c22c, 0x68861ce0e70c22c, 0x68861ce4e70c22c]
    0x3c3c3c3c3c2919191919282828282828191919193c3c3c3c3c3c3c191919181818181818182929293c3c3c3c3c3c19191919181818181818281919193c3c3c3c3c3c3c19191918181818181818292929 (by decide +kernel)

private def b60_105 : Batch 60 :=
  batch 60 [0x68940de0f60522c, 0x68940de4f60522c, 0x68941de0f70522c, 0x68941de4f70522c, 0x68960de0f60d22c, 0x68960de4f60d22c, 0x68961de0f70d22c, 0x68961de4f70d22c]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_106 : Batch 60 :=
  batch 60 [0x68c40ce0e60462c, 0x68c40ce4e60462c, 0x68c41ce0e70462c, 0x68c41ce4e70462c, 0x68c60ce0e60c62c, 0x68c60ce4e60c62c, 0x68c61ce0e70c62c, 0x68c61ce4e70c62c]
    0x2828282819191919191928282828283d3d3d3d3d3c3c3c3c3c3c3c1919191818181818181819191918181818181819191919181818181818191919193c3c3c3c3c3c3c19191918181818181818191919 (by decide +kernel)

private def b60_107 : Batch 60 :=
  batch 60 [0x68d40de0f60562c, 0x68d40de4f60562c, 0x68d41de0f70562c, 0x68d41de4f70562c, 0x68d60de0f60d62c, 0x68d60de4f60d62c, 0x68d61de0f70d62c, 0x68d61de4f70d62c]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_108 : Batch 60 :=
  batch 60 [0x6c844ce0e64426c, 0x6c844ce4e64426c, 0x6c845ce0e74426c, 0x6c845ce4e74426c, 0x6c864ce0e64c26c, 0x6c864ce4e64c26c, 0x6c865ce0e74c26c, 0x6c865ce4e74c26c]
    0x1818181818191919191918181818183d3d3d3d3d18181818181818191919181818181818181919193c3c3c3c3c3c19191919181818181818191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_109 : Batch 60 :=
  batch 60 [0x6c944de0f64526c, 0x6c944de4f64526c, 0x6c945de0f74526c, 0x6c945de4f74526c, 0x6c964de0f64d26c, 0x6c964de4f64d26c, 0x6c965de0f74d26c, 0x6c965de4f74d26c]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d181818183c191919191918181818183d3d3d3d3d181818183c191919191918181818183d3d3d3d3d (by decide +kernel)

private def b60_110 : Batch 60 :=
  batch 60 [0x6cc44ce0e64466c, 0x6cc44ce4e64466c, 0x6cc45ce0e74466c, 0x6cc45ce4e74466c, 0x6cc64ce0e64c66c, 0x6cc64ce4e64c66c, 0x6cc65ce0e74c66c, 0x6cc65ce4e74c66c]
    0x2828282819191919191918181818183d3d3d3d3d1818181818183c191919181818181818181919193c3c3c3c3c3c19191919181818181818191919191818181818183c19191918181818181818191919 (by decide +kernel)

private def b60_111 : Batch 60 :=
  batch 60 [0x6cd44de0f64566c, 0x6cd44de4f64566c, 0x6cd45de0f74566c, 0x6cd45de4f74566c, 0x6cd64de0f64d66c, 0x6cd64de4f64d66c, 0x6cd65de0f74d66c, 0x6cd65de4f74d66c]
    0x18181919191919191919181818183d3d3d3d3d3d181819191919191919191818183d3d3d3d3d3d3d1818181818191919191918181818183d3d3d3d3d1818181818191919191918181818183d3d3d3d3d (by decide +kernel)

private def b60_112 : Batch 60 :=
  batch 60 [0x71850c71c61431c, 0x71850c75c61431c, 0x71851c71c71431c, 0x71851c75c71431c, 0x71870c71c61c31c, 0x71870c75c61c31c, 0x71871c71c71c31c, 0x71871c75c71c31c]
    0x3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_113 : Batch 60 :=
  batch 60 [0x71950d71d61531c, 0x71950d75d61531c, 0x71951d71d71531c, 0x71951d75d71531c, 0x71970d71d61d31c, 0x71970d75d61d31c, 0x71971d71d71d31c, 0x71971d75d71d31c]
    0x18181819191919191919181818191919191919191818181818191919191918181818183d3d3d3d3d18181819191919191919181818191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_114 : Batch 60 :=
  batch 60 [0x71c50c71c61471c, 0x71c50c75c61471c, 0x71c51c71c71471c, 0x71c51c75c71471c, 0x71c70c71c61c71c, 0x71c70c75c61c71c, 0x71c71c71c71c71c, 0x71c71c75c71c71c]
    0x3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_115 : Batch 60 :=
  batch 60 [0x71d50d71d61571c, 0x71d50d75d61571c, 0x71d51d71d71571c, 0x71d51d75d71571c, 0x71d70d71d61d71c, 0x71d70d75d61d71c, 0x71d71d71d71d71c, 0x71d71d75d71d71c]
    0x18181819191919191919181818191919191919193c3c3c3c2929292929291818181829292929292918181819191919191919181818191919191919193c3c3c3c29292929292918181818292929292929 (by decide +kernel)

private def b60_116 : Batch 60 :=
  batch 60 [0x75854c71c65435c, 0x75854c75c65435c, 0x75855c71c75435c, 0x75855c75c75435c, 0x75874c71c65c35c, 0x75874c75c65c35c, 0x75875c71c75c35c, 0x75875c75c75c35c]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_117 : Batch 60 :=
  batch 60 [0x75954d71d65535c, 0x75954d75d65535c, 0x75955d71d75535c, 0x75955d75d75535c, 0x75974d71d65d35c, 0x75974d75d65d35c, 0x75975d71d75d35c, 0x75975d75d75d35c]
    0x181819191919191919192828281919191919191918181919191919191919181818183d3d3d3d3d3d28282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_118 : Batch 60 :=
  batch 60 [0x75c54c71c65475c, 0x75c54c75c65475c, 0x75c55c71c75475c, 0x75c55c75c75475c, 0x75c74c71c65c75c, 0x75c74c75c65c75c, 0x75c75c71c75c75c, 0x75c75c75c75c75c]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_119 : Batch 60 :=
  batch 60 [0x75d54d71d65575c, 0x75d54d75d65575c, 0x75d55d71d75575c, 0x75d55d75d75575c, 0x75d74d71d65d75c, 0x75d74d75d65d75c, 0x75d75d71d75d75c, 0x75d75d75d75d75c]
    0x1819191919191919191918183d3d3d3d3d3d3d3d18181919191919191919181818292929292929291819191919191919191918183d3d3d3d3d3d3d3d1818183c29292929292918181818292929292929 (by decide +kernel)

private def b60_120 : Batch 60 :=
  batch 60 [0x79850cf1e61433c, 0x79850cf5e61433c, 0x79851cf1e71433c, 0x79851cf5e71433c, 0x79870cf1e61c33c, 0x79870cf5e61c33c, 0x79871cf1e71c33c, 0x79871cf5e71c33c]
    0x3c3c3c3c3c1919191919282828282828191919193c3c3c3c3c1919191919181818181818183d3d3d3c3c3c3c3c1919191919181818181818191919193c3c3c3c3c1919191919181818181818183d3d3d (by decide +kernel)

private def b60_121 : Batch 60 :=
  batch 60 [0x79950df1f61533c, 0x79950df5f61533c, 0x79951df1f71533c, 0x79951df5f71533c, 0x79970df1f61d33c, 0x79970df5f61d33c, 0x79971df1f71d33c, 0x79971df5f71d33c]
    0x18181819191919191919181818191919191919191818181819191919191918181818183d3d3d3d3d181818191919191919191818183d1919191919193c3c3c3c3c191919191918181818183d3d3d3d3d (by decide +kernel)

private def b60_122 : Batch 60 :=
  batch 60 [0x79c50cf1e61473c, 0x79c50cf5e61473c, 0x79c51cf1e71473c, 0x79c51cf5e71473c, 0x79c70cf1e61c73c, 0x79c70cf5e61c73c, 0x79c71cf1e71c73c, 0x79c71cf5e71c73c]
    0x2828282819191919191918181818183d3d3d3d3d18181818181919191919181818181818292929293c3c3c3c1919191919191818181818183d3d3d3d3c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_123 : Batch 60 :=
  batch 60 [0x79d50df1f61573c, 0x79d50df5f61573c, 0x79d51df1f71573c, 0x79d51df5f71573c, 0x79d70df1f61d73c, 0x79d70df5f61d73c, 0x79d71df1f71d73c, 0x79d71df5f71d73c]
    0x1818181919191919191918181819191919191919181818181919191919191818181829292929292918181819191919191919181818191919191919191818181819191919191918181818292929292929 (by decide +kernel)

private def b60_124 : Batch 60 :=
  batch 60 [0x7d854cf1e65437c, 0x7d854cf5e65437c, 0x7d855cf1e75437c, 0x7d855cf5e75437c, 0x7d874cf1e65c37c, 0x7d874cf5e65c37c, 0x7d875cf1e75c37c, 0x7d875cf5e75c37c]
    0x18181818181919191919282828282819191919193c3c3c3c3c191919191918181818181919191919181818183c1919191919282828282819191919193c3c3c3c3c191919191918181818181919191919 (by decide +kernel)

private def b60_125 : Batch 60 :=
  batch 60 [0x7d954df1f65537c, 0x7d954df5f65537c, 0x7d955df1f75537c, 0x7d955df5f75537c, 0x7d974df1f65d37c, 0x7d974df5f65d37c, 0x7d975df1f75d37c, 0x7d975df5f75d37c]
    0x181819191919191919192828283d3d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d181819191919191919192828283d3d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d (by decide +kernel)

private def b60_126 : Batch 60 :=
  batch 60 [0x7dc54cf1e65477c, 0x7dc54cf5e65477c, 0x7dc55cf1e75477c, 0x7dc55cf5e75477c, 0x7dc74cf1e65c77c, 0x7dc74cf5e65c77c, 0x7dc75cf1e75c77c, 0x7dc75cf5e75c77c]
    0x28282828191919191919282828282819191919193c3c3c3c3c1919191919181818181819191919193c3c3c3c3c1919191919282828282819191919193c3c3c3c3c191919191918181818181919191919 (by decide +kernel)

private def b60_127 : Batch 60 :=
  batch 60 [0x7dd54df1f65577c, 0x7dd54df5f65577c, 0x7dd55df1f75577c, 0x7dd55df5f75577c, 0x7dd74df1f65d77c, 0x7dd74df5f65d77c, 0x7dd75df1f75d77c, 0x7dd75df5f75d77c]
    0x1819191919191919191918183d3d3d3d3d3d3d3d18181919191919191919181818292929292929291819191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918181829292929292929 (by decide +kernel)

private def b60_128 : Batch 60 :=
  batch 60 [0x8228a20a08a2882, 0x8228a20e08a2882, 0x8228b20a09a2882, 0x8228b20e09a2882, 0x822aa20a08aa882, 0x822aa20e08aa882, 0x822ab20a09aa882, 0x822ab20e09aa882]
    0x28282828282828191919181818181818181819193c3c3c3c3c3c3c3c19191818181818181818181928282828282828191919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_129 : Batch 60 :=
  batch 60 [0x8238a30a18a3882, 0x8238a30e18a3882, 0x8238b30a19a3882, 0x8238b30e19a3882, 0x823aa30a18ab882, 0x823aa30e18ab882, 0x823ab30a19ab882, 0x823ab30e19ab882]
    0x1818181818191919191918181818183d3d3d3d3d1818181818292929292918181818183d3d3d3d3d1818181818191919191918181818183d3d3d3d3d1818181818292929292918181818181829292929 (by decide +kernel)

private def b60_130 : Batch 60 :=
  batch 60 [0x8268a20a08a2c82, 0x8268a20e08a2c82, 0x8268b20a09a2c82, 0x8268b20e09a2c82, 0x826aa20a08aac82, 0x826aa20e08aac82, 0x826ab20a09aac82, 0x826ab20e09aac82]
    0x3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c3c292929181818181818181819193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c3c29292918181818181818181919 (by decide +kernel)

private def b60_131 : Batch 60 :=
  batch 60 [0x8278a30a18a3c82, 0x8278a30e18a3c82, 0x8278b30a19a3c82, 0x8278b30e19a3c82, 0x827aa30a18abc82, 0x827aa30e18abc82, 0x827ab30a19abc82, 0x827ab30e19abc82]
    0x1818181818191919191918181818183d3d3d3d3d1818181818292929292918181818183d191919191818181818191919191918181818183d3d3d3d3d1818181818292929292918181818181919191919 (by decide +kernel)

private def b60_132 : Batch 60 :=
  batch 60 [0x8628e20a08e28c2, 0x8628e20e08e28c2, 0x8628f20a09e28c2, 0x8628f20e09e28c2, 0x862ae20a08ea8c2, 0x862ae20e08ea8c2, 0x862af20a09ea8c2, 0x862af20e09ea8c2]
    0x2828282828281919191918181818181819191919181818181818181919191818181818181819191928282828282819191919181818181818191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_133 : Batch 60 :=
  batch 60 [0x8638e30a18e38c2, 0x8638e30e18e38c2, 0x8638f30a19e38c2, 0x8638f30e19e38c2, 0x863ae30a18eb8c2, 0x863ae30e18eb8c2, 0x863af30a19eb8c2, 0x863af30e19eb8c2]
    0x2828282819191919191918181818183d3d3d3d3d3c3c3c3c1919191919191818181818183d3d3d3d28282828191919191919181818181819191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_134 : Batch 60 :=
  batch 60 [0x8668e20a08e2cc2, 0x8668e20e08e2cc2, 0x8668f20a09e2cc2, 0x8668f20e09e2cc2, 0x866ae20a08eacc2, 0x866ae20e08eacc2, 0x866af20a09eacc2, 0x866af20e09eacc2]
    0x3c3c3c3c3c191919191918181818183d3d3d3d3d1818181818183c191919181818181818181919193c3c3c3c3c1919191919181818181818191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_135 : Batch 60 :=
  batch 60 [0x8678e30a18e3cc2, 0x8678e30e18e3cc2, 0x8678f30a19e3cc2, 0x8678f30e19e3cc2, 0x867ae30a18ebcc2, 0x867ae30e18ebcc2, 0x867af30a19ebcc2, 0x867af30e19ebcc2]
    0x3c3c3c1919191919191918181818183d3d3d3d3d1818181819191919191918181818183d3d3d3d3d3c3c3c1919191919191918181818183d3d3d3d3d1818181829292929292918181818183d3d3d3d3d (by decide +kernel)

private def b60_136 : Batch 60 :=
  batch 60 [0x8a28a28a28a28a2, 0x8a28a28e28a28a2, 0x8a28b28a29a28a2, 0x8a28b28e29a28a2, 0x8a2aa28a28aa8a2, 0x8a2aa28e28aa8a2, 0x8a2ab28a29aa8a2, 0x8a2ab28e29aa8a2]
    0x282828282828191919192828282828283d1919193c3c3c3c3c3c3c3c19191818181818181818181928282828282828191919181818181818181819193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_137 : Batch 60 :=
  batch 60 [0x8a38a38a38a38a2, 0x8a38a38e38a38a2, 0x8a38b38a39a38a2, 0x8a38b38e39a38a2, 0x8a3aa38a38ab8a2, 0x8a3aa38e38ab8a2, 0x8a3ab38a39ab8a2, 0x8a3ab38e39ab8a2]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_138 : Batch 60 :=
  batch 60 [0x8a68a28a28a2ca2, 0x8a68a28e28a2ca2, 0x8a68b28a29a2ca2, 0x8a68b28e29a2ca2, 0x8a6aa28a28aaca2, 0x8a6aa28e28aaca2, 0x8a6ab28a29aaca2, 0x8a6ab28e29aaca2]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929293c3c3c3c3c3c19191919181818181818181819191818181818181829292918181818181818181919 (by decide +kernel)

private def b60_139 : Batch 60 :=
  batch 60 [0x8a78a38a38a3ca2, 0x8a78a38e38a3ca2, 0x8a78b38a39a3ca2, 0x8a78b38e39a3ca2, 0x8a7aa38a38abca2, 0x8a7aa38e38abca2, 0x8a7ab38a39abca2, 0x8a7ab38e39abca2]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_140 : Batch 60 :=
  batch 60 [0x8e28e28a28e28e2, 0x8e28e28e28e28e2, 0x8e28f28a29e28e2, 0x8e28f28e29e28e2, 0x8e2ae28a28ea8e2, 0x8e2ae28e28ea8e2, 0x8e2af28a29ea8e2, 0x8e2af28e29ea8e2]
    0x282828282828191919192828282828283d3d3d3d1818181818181819191918181818181818191919282828282828191919192828282828283d3d3d3d1818181818181819191918181818181818191919 (by decide +kernel)

private def b60_141 : Batch 60 :=
  batch 60 [0x8e38e38a38e38e2, 0x8e38e38e38e38e2, 0x8e38f38a39e38e2, 0x8e38f38e39e38e2, 0x8e3ae38a38eb8e2, 0x8e3ae38e38eb8e2, 0x8e3af38a39eb8e2, 0x8e3af38e39eb8e2]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d (by decide +kernel)

private def b60_142 : Batch 60 :=
  batch 60 [0x8e68e28a28e2ce2, 0x8e68e28e28e2ce2, 0x8e68f28a29e2ce2, 0x8e68f28e29e2ce2, 0x8e6ae28a28eace2, 0x8e6ae28e28eace2, 0x8e6af28a29eace2, 0x8e6af28e29eace2]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818191919181818181818181919193c3c3c3c3c1919191919181818181819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_143 : Batch 60 :=
  batch 60 [0x8e78e38a38e3ce2, 0x8e78e38e38e3ce2, 0x8e78f38a39e3ce2, 0x8e78f38e39e3ce2, 0x8e7ae38a38ebce2, 0x8e7ae38e38ebce2, 0x8e7af38a39ebce2, 0x8e7af38e39ebce2]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d (by decide +kernel)

private def b60_144 : Batch 60 :=
  batch 60 [0x9329a21b08b2992, 0x9329a21f08b2992, 0x9329b21b09b2992, 0x9329b21f09b2992, 0x932ba21b08ba992, 0x932ba21f08ba992, 0x932bb21b09ba992, 0x932bb21f09ba992]
    0x3c3c3c3c3c1919191919181818181819191919193c3c3c3c3c1919191919181818181819191919193c3c3c3c3c3c3c191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_145 : Batch 60 :=
  batch 60 [0x9339a31b18b3992, 0x9339a31f18b3992, 0x9339b31b19b3992, 0x9339b31f19b3992, 0x933ba31b18bb992, 0x933ba31f18bb992, 0x933bb31b19bb992, 0x933bb31f19bb992]
    0x181818191919191919191818183d19191919191918181818191919191919181818183d3d3d3d3d3d181818191919191919191818183d1919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_146 : Batch 60 :=
  batch 60 [0x9369a21b08b2d92, 0x9369a21f08b2d92, 0x9369b21b09b2d92, 0x9369b21f09b2d92, 0x936ba21b08bad92, 0x936ba21f08bad92, 0x936bb21b09bad92, 0x936bb21f09bad92]
    0x3c3c3c3c3c191919191918181818183d191919193c3c3c3c3c191919191918181818183d191919193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_147 : Batch 60 :=
  batch 60 [0x9379a31b18b3d92, 0x9379a31f18b3d92, 0x9379b31b19b3d92, 0x9379b31f19b3d92, 0x937ba31b18bbd92, 0x937ba31f18bbd92, 0x937bb31b19bbd92, 0x937bb31f19bbd92]
    0x181818191919191919191818181919191919191918181818191919191919181818183d3d3d3d3d3d18181819191919191919181818191919191919193c3c3c3c3c191919191918181818181919191919 (by decide +kernel)

private def b60_148 : Batch 60 :=
  batch 60 [0x9729e21b08f29d2, 0x9729e21f08f29d2, 0x9729f21b09f29d2, 0x9729f21f09f29d2, 0x972be21b08fa9d2, 0x972be21f08fa9d2, 0x972bf21b09fa9d2, 0x972bf21f09fa9d2]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_149 : Batch 60 :=
  batch 60 [0x9739e31b18f39d2, 0x9739e31f18f39d2, 0x9739f31b19f39d2, 0x9739f31f19f39d2, 0x973be31b18fb9d2, 0x973be31f18fb9d2, 0x973bf31b19fb9d2, 0x973bf31f19fb9d2]
    0x181818191919191919191818183d3d3d3d3d3d3d1818181819191919191918181818191919191919181818191919191919191818183d3d3d3d3d3d3d3c3c3c3c3c292929292918181818181829292929 (by decide +kernel)

private def b60_150 : Batch 60 :=
  batch 60 [0x9769e21b08f2dd2, 0x9769e21f08f2dd2, 0x9769f21b09f2dd2, 0x9769f21f09f2dd2, 0x976be21b08fadd2, 0x976be21f08fadd2, 0x976bf21b09fadd2, 0x976bf21f09fadd2]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_151 : Batch 60 :=
  batch 60 [0x9779e31b18f3dd2, 0x9779e31f18f3dd2, 0x9779f31b19f3dd2, 0x9779f31f19f3dd2, 0x977be31b18fbdd2, 0x977be31f18fbdd2, 0x977bf31b19fbdd2, 0x977bf31f19fbdd2]
    0x282828191919191919191818183d3d3d3d3d3d3d18181829191919191919181818183d3d3d3d3d3d282828191919191919191818183d3d3d3d3d3d3d1818181829292929292918181818283d3d3d3d3d (by decide +kernel)

private def b60_152 : Batch 60 :=
  batch 60 [0x9b29a29b28b29b2, 0x9b29a29f28b29b2, 0x9b29b29b29b29b2, 0x9b29b29f29b29b2, 0x9b2ba29b28ba9b2, 0x9b2ba29f28ba9b2, 0x9b2bb29b29ba9b2, 0x9b2bb29f29ba9b2]
    0x3c3c3c3c3c1919191919181818181819191919193c3c3c3c3c1919191919181818181819191919193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c3c19191918181818181818181919 (by decide +kernel)

private def b60_153 : Batch 60 :=
  batch 60 [0x9b39a39b38b39b2, 0x9b39a39f38b39b2, 0x9b39b39b39b39b2, 0x9b39b39f39b39b2, 0x9b3ba39b38bb9b2, 0x9b3ba39f38bb9b2, 0x9b3bb39b39bb9b2, 0x9b3bb39f39bb9b2]
    0x1818181919191919191918181819191919191919181818182919191919191818181829191919191918181819191919191919181818191919191919191818181829292929292918181818292929292929 (by decide +kernel)

private def b60_154 : Batch 60 :=
  batch 60 [0x9b69a29b28b2db2, 0x9b69a29f28b2db2, 0x9b69b29b29b2db2, 0x9b69b29f29b2db2, 0x9b6ba29b28badb2, 0x9b6ba29f28badb2, 0x9b6bb29b29badb2, 0x9b6bb29f29badb2]
    0x2828282819191919191918181818183d191919193c3c3c3c3c191919191918181818183d191919193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_155 : Batch 60 :=
  batch 60 [0x9b79a39b38b3db2, 0x9b79a39f38b3db2, 0x9b79b39b39b3db2, 0x9b79b39f39b3db2, 0x9b7ba39b38bbdb2, 0x9b7ba39f38bbdb2, 0x9b7bb39b39bbdb2, 0x9b7bb39f39bbdb2]
    0x1818181919191919191918181819191919191919181818182919191919191818181829191919191918181819191919191919181818191919191919191818181829292929292918181818292929292929 (by decide +kernel)

private def b60_156 : Batch 60 :=
  batch 60 [0x9f29e29b28f29f2, 0x9f29e29f28f29f2, 0x9f29f29b29f29f2, 0x9f29f29f29f29f2, 0x9f2be29b28fa9f2, 0x9f2be29f28fa9f2, 0x9f2bf29b29fa9f2, 0x9f2bf29f29fa9f2]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181819191919181818181818191919191818181818181919191918181818181819191919 (by decide +kernel)

private def b60_157 : Batch 60 :=
  batch 60 [0x9f39e39b38f39f2, 0x9f39e39f38f39f2, 0x9f39f39b39f39f2, 0x9f39f39f39f39f2, 0x9f3be39b38fb9f2, 0x9f3be39f38fb9f2, 0x9f3bf39b39fb9f2, 0x9f3bf39f39fb9f2]
    0x1819191919191919191918183d3d3d3d3d3d3d3d18181919191919191919181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918181818292929292929 (by decide +kernel)

private def b60_158 : Batch 60 :=
  batch 60 [0x9f69e29b28f2df2, 0x9f69e29f28f2df2, 0x9f69f29b29f2df2, 0x9f69f29f29f2df2, 0x9f6be29b28fadf2, 0x9f6be29f28fadf2, 0x9f6bf29b29fadf2, 0x9f6bf29f29fadf2]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_159 : Batch 60 :=
  batch 60 [0x9f79e39b38f3df2, 0x9f79e39f38f3df2, 0x9f79f39b39f3df2, 0x9f79f39f39f3df2, 0x9f7be39b38fbdf2, 0x9f7be39f38fbdf2, 0x9f7bf39b39fbdf2, 0x9f7bf39f39fbdf2]
    0x1819191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d1819191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_160 : Batch 60 :=
  batch 60 [0xa2a8aa2a8aa2a8a, 0xa2a8aa2e8aa2a8a, 0xa2a8ba2a8ba2a8a, 0xa2a8ba2e8ba2a8a, 0xa2aaaa2a8aaaa8a, 0xa2aaaa2e8aaaa8a, 0xa2aaba2a8baaa8a, 0xa2aaba2e8baaa8a]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919282828282828191919193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_161 : Batch 60 :=
  batch 60 [0xa2b8ab2a9aa3a8a, 0xa2b8ab2e9aa3a8a, 0xa2b8bb2a9ba3a8a, 0xa2b8bb2e9ba3a8a, 0xa2baab2a9aaba8a, 0xa2baab2e9aaba8a, 0xa2babb2a9baba8a, 0xa2babb2e9baba8a]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818292929292918181818181829292929 (by decide +kernel)

private def b60_162 : Batch 60 :=
  batch 60 [0xa2e8aa2a8aa2e8a, 0xa2e8aa2e8aa2e8a, 0xa2e8ba2a8ba2e8a, 0xa2e8ba2e8ba2e8a, 0xa2eaaa2a8aaae8a, 0xa2eaaa2e8aaae8a, 0xa2eaba2a8baae8a, 0xa2eaba2e8baae8a]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929292828282819191919191918181818183d3d3d3d3d1818181818181829292918181818181818292929 (by decide +kernel)

private def b60_163 : Batch 60 :=
  batch 60 [0xa2f8ab2a9aa3e8a, 0xa2f8ab2e9aa3e8a, 0xa2f8bb2a9ba3e8a, 0xa2f8bb2e9ba3e8a, 0xa2faab2a9aabe8a, 0xa2faab2e9aabe8a, 0xa2fabb2a9babe8a, 0xa2fabb2e9babe8a]
    0x2828282819191919191918181818181919191919181818181819191919191818181818292929292928282828191919191919181818181819191919191818181818292929292918181818182929292929 (by decide +kernel)

private def b60_164 : Batch 60 :=
  batch 60 [0xa6a8ea2a8ae2aca, 0xa6a8ea2e8ae2aca, 0xa6a8fa2a8be2aca, 0xa6a8fa2e8be2aca, 0xa6aaea2a8aeaaca, 0xa6aaea2e8aeaaca, 0xa6aafa2a8beaaca, 0xa6aafa2e8beaaca]
    0x282828282828191919192828282828283d3d3d3d1818181818181819191918181818181818191919282828282828191919192828282828283d1919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_165 : Batch 60 :=
  batch 60 [0xa6b8eb2a9ae3aca, 0xa6b8eb2e9ae3aca, 0xa6b8fb2a9be3aca, 0xa6b8fb2e9be3aca, 0xa6baeb2a9aebaca, 0xa6baeb2e9aebaca, 0xa6bafb2a9bebaca, 0xa6bafb2e9bebaca]
    0x18181919191919191919282828283d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181819191919191919282828283d19191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_166 : Batch 60 :=
  batch 60 [0xa6e8ea2a8ae2eca, 0xa6e8ea2e8ae2eca, 0xa6e8fa2a8be2eca, 0xa6e8fa2e8be2eca, 0xa6eaea2a8aeaeca, 0xa6eaea2e8aeaeca, 0xa6eafa2a8beaeca, 0xa6eafa2e8beaeca]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818191919181818181818181919192828282819191919191918181818183d3d3d3d3d1818181818181819191918181818181818191919 (by decide +kernel)

private def b60_167 : Batch 60 :=
  batch 60 [0xa6f8eb2a9ae3eca, 0xa6f8eb2e9ae3eca, 0xa6f8fb2a9be3eca, 0xa6f8fb2e9be3eca, 0xa6faeb2a9aebeca, 0xa6faeb2e9aebeca, 0xa6fafb2a9bebeca, 0xa6fafb2e9bebeca]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d3c3c3c3c29292929292918181818181919191919 (by decide +kernel)

private def b60_168 : Batch 60 :=
  batch 60 [0xaaa8aaaaaaa2aaa, 0xaaa8aaaeaaa2aaa, 0xaaa8baaaaba2aaa, 0xaaa8baaeaba2aaa, 0xaaaaaaaaaaaaaaa, 0xaaaaaaaeaaaaaaa, 0xaaaabaaaabaaaaa, 0xaaaabaaeabaaaaa]
    0x28282828282819191919282828282828191919193c3c3c3c3c3c3c3c19191818181818181818181928282828282819191919282828282828191919193c3c3c3c3c3c3c3c191918181818181818181819 (by decide +kernel)

private def b60_169 : Batch 60 :=
  batch 60 [0xaab8abaabaa3aaa, 0xaab8abaebaa3aaa, 0xaab8bbaabba3aaa, 0xaab8bbaebba3aaa, 0xaabaabaabaabaaa, 0xaabaabaebaabaaa, 0xaababbaabbabaaa, 0xaababbaebbabaaa]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_170 : Batch 60 :=
  batch 60 [0xaae8aaaaaaa2eaa, 0xaae8aaaeaaa2eaa, 0xaae8baaaaba2eaa, 0xaae8baaeaba2eaa, 0xaaeaaaaaaaaaeaa, 0xaaeaaaaeaaaaeaa, 0xaaeabaaaabaaeaa, 0xaaeabaaeabaaeaa]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818292929181818181818182929292828282819191919191918181818183d3d3d3d3d1818181818181829292918181818181818292929 (by decide +kernel)

private def b60_171 : Batch 60 :=
  batch 60 [0xaaf8abaabaa3eaa, 0xaaf8abaebaa3eaa, 0xaaf8bbaabba3eaa, 0xaaf8bbaebba3eaa, 0xaafaabaabaabeaa, 0xaafaabaebaabeaa, 0xaafabbaabbabeaa, 0xaafabbaebbabeaa]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191928282828191919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_172 : Batch 60 :=
  batch 60 [0xaea8eaaaaae2aea, 0xaea8eaaeaae2aea, 0xaea8faaaabe2aea, 0xaea8faaeabe2aea, 0xaeaaeaaaaaeaaea, 0xaeaaeaaeaaeaaea, 0xaeaafaaaabeaaea, 0xaeaafaaeabeaaea]
    0x282828282828191919192828282828283d3d3d3d1818181818181819191918181818181818191919282828282828191919192828282828283d3d3d3d1818181818181819191918181818181818191919 (by decide +kernel)

private def b60_173 : Batch 60 :=
  batch 60 [0xaeb8ebaabae3aea, 0xaeb8ebaebae3aea, 0xaeb8fbaabbe3aea, 0xaeb8fbaebbe3aea, 0xaebaebaabaebaea, 0xaebaebaebaebaea, 0xaebafbaabbebaea, 0xaebafbaebbebaea]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d (by decide +kernel)

private def b60_174 : Batch 60 :=
  batch 60 [0xaee8eaaaaae2eea, 0xaee8eaaeaae2eea, 0xaee8faaaabe2eea, 0xaee8faaeabe2eea, 0xaeeaeaaaaaeaeea, 0xaeeaeaaeaaeaeea, 0xaeeafaaaabeaeea, 0xaeeafaaeabeaeea]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818191919181818181818181919192828282819191919191918181818183d3d3d3d3d1818181818181819191918181818181818191919 (by decide +kernel)

private def b60_175 : Batch 60 :=
  batch 60 [0xaef8ebaabae3eea, 0xaef8ebaebae3eea, 0xaef8fbaabbe3eea, 0xaef8fbaebbe3eea, 0xaefaebaabaebeea, 0xaefaebaebaebeea, 0xaefafbaabbebeea, 0xaefafbaebbebeea]
    0x18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d18181919191919191919181818183d3d3d3d3d3d (by decide +kernel)

private def b60_176 : Batch 60 :=
  batch 60 [0xb3a9aa3b8ab2b9a, 0xb3a9aa3f8ab2b9a, 0xb3a9ba3b8bb2b9a, 0xb3a9ba3f8bb2b9a, 0xb3abaa3b8abab9a, 0xb3abaa3f8abab9a, 0xb3abba3b8bbab9a, 0xb3abba3f8bbab9a]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_177 : Batch 60 :=
  batch 60 [0xb3b9ab3b9ab3b9a, 0xb3b9ab3f9ab3b9a, 0xb3b9bb3b9bb3b9a, 0xb3b9bb3f9bb3b9a, 0xb3bbab3b9abbb9a, 0xb3bbab3f9abbb9a, 0xb3bbbb3b9bbbb9a, 0xb3bbbb3f9bbbb9a]
    0x3c3c191919191919191928282819191919191919181818182929292929291818181819191919191928282819191919191919282828191919191919193c3c3c3c3c292929292918181818181829292929 (by decide +kernel)

private def b60_178 : Batch 60 :=
  batch 60 [0xb3e9aa3b8ab2f9a, 0xb3e9aa3f8ab2f9a, 0xb3e9ba3b8bb2f9a, 0xb3e9ba3f8bb2f9a, 0xb3ebaa3b8abaf9a, 0xb3ebaa3f8abaf9a, 0xb3ebba3b8bbaf9a, 0xb3ebba3f8bbaf9a]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191928282828191919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_179 : Batch 60 :=
  batch 60 [0xb3f9ab3b9ab3f9a, 0xb3f9ab3f9ab3f9a, 0xb3f9bb3b9bb3f9a, 0xb3f9bb3f9bb3f9a, 0xb3fbab3b9abbf9a, 0xb3fbab3f9abbf9a, 0xb3fbbb3b9bbbf9a, 0xb3fbbb3f9bbbf9a]
    0x2819191919191919191928283d3d3d3d3d3d3d3d18181818292929292929181818182929292929291819191919191919191928283d3d3d3d3d3d3d3d1818181818292929292918181818182929292929 (by decide +kernel)

private def b60_180 : Batch 60 :=
  batch 60 [0xb7a9ea3b8af2bda, 0xb7a9ea3f8af2bda, 0xb7a9fa3b8bf2bda, 0xb7a9fa3f8bf2bda, 0xb7abea3b8afabda, 0xb7abea3f8afabda, 0xb7abfa3b8bfabda, 0xb7abfa3f8bfabda]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181829292929 (by decide +kernel)

private def b60_181 : Batch 60 :=
  batch 60 [0xb7b9eb3b9af3bda, 0xb7b9eb3f9af3bda, 0xb7b9fb3b9bf3bda, 0xb7b9fb3f9bf3bda, 0xb7bbeb3b9afbbda, 0xb7bbeb3f9afbbda, 0xb7bbfb3b9bfbbda, 0xb7bbfb3f9bfbbda]
    0x181819191919191919192828281919191919191918181919191919191919181818183d3d3d3d3d3d2828281919191919191928282819191919191919181818183c191919191918181818181829292929 (by decide +kernel)

private def b60_182 : Batch 60 :=
  batch 60 [0xb7e9ea3b8af2fda, 0xb7e9ea3f8af2fda, 0xb7e9fa3b8bf2fda, 0xb7e9fa3f8bf2fda, 0xb7ebea3b8afafda, 0xb7ebea3f8afafda, 0xb7ebfa3b8bfafda, 0xb7ebfa3f8bfafda]
    0x2828282819191919191918181818191919191919181818181819191919191818181818191919191928282828191919191919181818281919191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_183 : Batch 60 :=
  batch 60 [0xb7f9eb3b9af3fda, 0xb7f9eb3f9af3fda, 0xb7f9fb3b9bf3fda, 0xb7f9fb3f9bf3fda, 0xb7fbeb3b9afbfda, 0xb7fbeb3f9afbfda, 0xb7fbfb3b9bfbfda, 0xb7fbfb3f9bfbfda]
    0x1819191919191919191928283d3d3d3d3d3d3d3d181819191919191919191818183d3d3d3d3d3d3d2819191919191919191928283d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_184 : Batch 60 :=
  batch 60 [0xbba9aabbaab2bba, 0xbba9aabfaab2bba, 0xbba9babbabb2bba, 0xbba9babfabb2bba, 0xbbabaabbaababba, 0xbbabaabfaababba, 0xbbabbabbabbabba, 0xbbabbabfabbabba]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_185 : Batch 60 :=
  batch 60 [0xbbb9abbbbab3bba, 0xbbb9abbfbab3bba, 0xbbb9bbbbbbb3bba, 0xbbb9bbbfbbb3bba, 0xbbbbabbbbabbbba, 0xbbbbabbfbabbbba, 0xbbbbbbbbbbbbbba, 0xbbbbbbbfbbbbbba]
    0x181919191919191919191819191919191919191918181818292929292929181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_186 : Batch 60 :=
  batch 60 [0xbbe9aabbaab2fba, 0xbbe9aabfaab2fba, 0xbbe9babbabb2fba, 0xbbe9babfabb2fba, 0xbbebaabbaabafba, 0xbbebaabfaabafba, 0xbbebbabbabbafba, 0xbbebbabfabbafba]
    0x2828282819191919191918181818181919191919181818181819191919191818181818191919191928282828191919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_187 : Batch 60 :=
  batch 60 [0xbbf9abbbbab3fba, 0xbbf9abbfbab3fba, 0xbbf9bbbbbbb3fba, 0xbbf9bbbfbbb3fba, 0xbbfbabbbbabbfba, 0xbbfbabbfbabbfba, 0xbbfbbbbbbbbbfba, 0xbbfbbbbfbbbbfba]
    0x181919191919191919191819191919191919191918181818292929292929181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_188 : Batch 60 :=
  batch 60 [0xbfa9eabbaaf2bfa, 0xbfa9eabfaaf2bfa, 0xbfa9fabbabf2bfa, 0xbfa9fabfabf2bfa, 0xbfabeabbaafabfa, 0xbfabeabfaafabfa, 0xbfabfabbabfabfa, 0xbfabfabfabfabfa]
    0x1818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_189 : Batch 60 :=
  batch 60 [0xbfb9ebbbbaf3bfa, 0xbfb9ebbfbaf3bfa, 0xbfb9fbbbbbf3bfa, 0xbfb9fbbfbbf3bfa, 0xbfbbebbbbafbbfa, 0xbfbbebbfbafbbfa, 0xbfbbfbbbbbfbbfa, 0xbfbbfbbfbbfbbfa]
    0x181919191919191919191819191919191919191918181919191919191919181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d3c3c191919191919191918181818292929292929 (by decide +kernel)

private def b60_190 : Batch 60 :=
  batch 60 [0xbfe9eabbaaf2ffa, 0xbfe9eabfaaf2ffa, 0xbfe9fabbabf2ffa, 0xbfe9fabfabf2ffa, 0xbfebeabbaafaffa, 0xbfebeabfaafaffa, 0xbfebfabbabfaffa, 0xbfebfabfabfaffa]
    0x2828282819191919191918181818191919191919181818181819191919191818181818191919191928282828191919191919181818181919191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_191 : Batch 60 :=
  batch 60 [0xbff9ebbbbaf3ffa, 0xbff9ebbfbaf3ffa, 0xbff9fbbbbbf3ffa, 0xbff9fbbfbbf3ffa, 0xbffbebbbbafbffa, 0xbffbebbfbafbffa, 0xbffbfbbbbbfbffa, 0xbffbfbbfbbfbffa]
    0x181919191919191919191819191919191919191918181919191919191919181819191919191919191819191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_192 : Batch 60 :=
  batch 60 [0xc22ca64a4ca6886, 0xc22ca64e4ca6886, 0xc22cb64a4da6886, 0xc22cb64e4da6886, 0xc22ea64a4cae886, 0xc22ea64e4cae886, 0xc22eb64a4dae886, 0xc22eb64e4dae886]
    0x181818181819191919191818181818191919191918181818181818191919181818181818181919193c3c3c3c3c3c3c191919181818181818181819191818181818183c19191918181818181818181919 (by decide +kernel)

private def b60_193 : Batch 60 :=
  batch 60 [0xc23ca74a5ca7886, 0xc23ca74e5ca7886, 0xc23cb74a5da7886, 0xc23cb74e5da7886, 0xc23ea74a5caf886, 0xc23ea74e5caf886, 0xc23eb74a5daf886, 0xc23eb74e5daf886]
    0x181818181819191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818183d3d3d3d3d3c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_194 : Batch 60 :=
  batch 60 [0xc26ca64a4ca6c86, 0xc26ca64e4ca6c86, 0xc26cb64a4da6c86, 0xc26cb64e4da6c86, 0xc26ea64a4caec86, 0xc26ea64e4caec86, 0xc26eb64a4daec86, 0xc26eb64e4daec86]
    0x282828282819191919191818181818191919191918181818181818191919181818181818181919193c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c3c19191918181818181818181919 (by decide +kernel)

private def b60_195 : Batch 60 :=
  batch 60 [0xc27ca74a5ca7c86, 0xc27ca74e5ca7c86, 0xc27cb74a5da7c86, 0xc27cb74e5da7c86, 0xc27ea74a5cafc86, 0xc27ea74e5cafc86, 0xc27eb74a5dafc86, 0xc27eb74e5dafc86]
    0x18181818191919191919181818183d1919191919181818181919191919191818181819191919191918181818191919191919181818183d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_196 : Batch 60 :=
  batch 60 [0xc62ce64a4ce68c6, 0xc62ce64e4ce68c6, 0xc62cf64a4de68c6, 0xc62cf64e4de68c6, 0xc62ee64a4cee8c6, 0xc62ee64e4cee8c6, 0xc62ef64a4dee8c6, 0xc62ef64e4dee8c6]
    0x2828282828191919191928282828281919191919181818181818181919191818181818181819191918181818181919191919181818181819191919193c3c3c3c3c3c3c19191918181818181818191919 (by decide +kernel)

private def b60_197 : Batch 60 :=
  batch 60 [0xc63ce74a5ce78c6, 0xc63ce74e5ce78c6, 0xc63cf74a5de78c6, 0xc63cf74e5de78c6, 0xc63ee74a5cef8c6, 0xc63ee74e5cef8c6, 0xc63ef74a5def8c6, 0xc63ef74e5def8c6]
    0x3c3c3c19191919191919181818183d3d3d3d3d3d181818182929292929291818181818191919191928282828191919191919282828283d3d3d3d3d3d3c3c3c3c3c292929292918181818181829292929 (by decide +kernel)

private def b60_198 : Batch 60 :=
  batch 60 [0xc66ce64a4ce6cc6, 0xc66ce64e4ce6cc6, 0xc66cf64a4de6cc6, 0xc66cf64e4de6cc6, 0xc66ee64a4ceecc6, 0xc66ee64e4ceecc6, 0xc66ef64a4deecc6, 0xc66ef64e4deecc6]
    0x2828282828191919191928282828281919191919181818181818181919191818181818181819191928282828281919191919282828282819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_199 : Batch 60 :=
  batch 60 [0xc67ce74a5ce7cc6, 0xc67ce74e5ce7cc6, 0xc67cf74a5de7cc6, 0xc67cf74e5de7cc6, 0xc67ee74a5cefcc6, 0xc67ee74e5cefcc6, 0xc67ef74a5defcc6, 0xc67ef74e5defcc6]
    0x3c3c3c19191919191919181818183d3d3d3d3d3d3c3c3c3c191919191919181818183d3d3d3d3d3d18181819191919191919181818183d3d3d3d3d3d3c3c3c3c29191919191918181818183d3d3d3d3d (by decide +kernel)

private def b60_200 : Batch 60 :=
  batch 60 [0xca2ca6ca6ca68a6, 0xca2ca6ce6ca68a6, 0xca2cb6ca6da68a6, 0xca2cb6ce6da68a6, 0xca2ea6ca6cae8a6, 0xca2ea6ce6cae8a6, 0xca2eb6ca6dae8a6, 0xca2eb6ce6dae8a6]
    0x2828282828191919191918181818183d1919191918181818181818191919181818181818181919193c3c3c3c3c3c191919191818181818181818191918181818183c1819191918181818181818181919 (by decide +kernel)

private def b60_201 : Batch 60 :=
  batch 60 [0xca3ca7ca7ca78a6, 0xca3ca7ce7ca78a6, 0xca3cb7ca7da78a6, 0xca3cb7ce7da78a6, 0xca3ea7ca7caf8a6, 0xca3ea7ce7caf8a6, 0xca3eb7ca7daf8a6, 0xca3eb7ce7daf8a6]
    0x1818181919191919191918181819191919191919181818181919191919191818181829191919191918181819191919191919181818191919191919191818181829292929292918181818292929292929 (by decide +kernel)

private def b60_202 : Batch 60 :=
  batch 60 [0xca6ca6ca6ca6ca6, 0xca6ca6ce6ca6ca6, 0xca6cb6ca6da6ca6, 0xca6cb6ce6da6ca6, 0xca6ea6ca6caeca6, 0xca6ea6ce6caeca6, 0xca6eb6ca6daeca6, 0xca6eb6ce6daeca6]
    0x2828282819191919191918181818183d3d3d3d3d18181818181818191919181818181818181919193c3c3c3c3c3c19191919181818181818181819191818181818181819191918181818181818181919 (by decide +kernel)

private def b60_203 : Batch 60 :=
  batch 60 [0xca7ca7ca7ca7ca6, 0xca7ca7ce7ca7ca6, 0xca7cb7ca7da7ca6, 0xca7cb7ce7da7ca6, 0xca7ea7ca7cafca6, 0xca7ea7ce7cafca6, 0xca7eb7ca7dafca6, 0xca7eb7ce7dafca6]
    0x1818181919191919191918181819191919191919181818191919191919191818181919191919191918181819191919191919181818191919191919191818181919191919191918181819191919191919 (by decide +kernel)

private def b60_204 : Batch 60 :=
  batch 60 [0xce2ce6ca6ce68e6, 0xce2ce6ce6ce68e6, 0xce2cf6ca6de68e6, 0xce2cf6ce6de68e6, 0xce2ee6ca6cee8e6, 0xce2ee6ce6cee8e6, 0xce2ef6ca6dee8e6, 0xce2ef6ce6dee8e6]
    0x2828282828191919191918181818181919191919181818181818181919191818181818181819191928282828281919191919282828282819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_205 : Batch 60 :=
  batch 60 [0xce3ce7ca7ce78e6, 0xce3ce7ce7ce78e6, 0xce3cf7ca7de78e6, 0xce3cf7ce7de78e6, 0xce3ee7ca7cef8e6, 0xce3ee7ce7cef8e6, 0xce3ef7ca7def8e6, 0xce3ef7ce7def8e6]
    0x1818191919191919191918183d3d3d3d3d3d3d3d18181919191919191919181818182929292929291818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918181818292929292929 (by decide +kernel)

private def b60_206 : Batch 60 :=
  batch 60 [0xce6ce6ca6ce6ce6, 0xce6ce6ce6ce6ce6, 0xce6cf6ca6de6ce6, 0xce6cf6ce6de6ce6, 0xce6ee6ca6ceece6, 0xce6ee6ce6ceece6, 0xce6ef6ca6deece6, 0xce6ef6ce6deece6]
    0x2828282819191919191918181818181919191919181818181818181919191818181818181819191918181818181919191919282828282819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_207 : Batch 60 :=
  batch 60 [0xce7ce7ca7ce7ce6, 0xce7ce7ce7ce7ce6, 0xce7cf7ca7de7ce6, 0xce7cf7ce7de7ce6, 0xce7ee7ca7cefce6, 0xce7ee7ce7cefce6, 0xce7ef7ca7defce6, 0xce7ef7ce7defce6]
    0x1818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_208 : Batch 60 :=
  batch 60 [0xd32da65b4cb6996, 0xd32da65f4cb6996, 0xd32db65b4db6996, 0xd32db65f4db6996, 0xd32fa65b4cbe996, 0xd32fa65f4cbe996, 0xd32fb65b4dbe996, 0xd32fb65f4dbe996]
    0x3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_209 : Batch 60 :=
  batch 60 [0xd33da75b5cb7996, 0xd33da75f5cb7996, 0xd33db75b5db7996, 0xd33db75f5db7996, 0xd33fa75b5cbf996, 0xd33fa75f5cbf996, 0xd33fb75b5dbf996, 0xd33fb75f5dbf996]
    0x282828191919191919191818181919191919191918181819191919191919181818183d191919191918181819191919191919181818191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_210 : Batch 60 :=
  batch 60 [0xd36da65b4cb6d96, 0xd36da65f4cb6d96, 0xd36db65b4db6d96, 0xd36db65f4db6d96, 0xd36fa65b4cbed96, 0xd36fa65f4cbed96, 0xd36fb65b4dbed96, 0xd36fb65f4dbed96]
    0x3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_211 : Batch 60 :=
  batch 60 [0xd37da75b5cb7d96, 0xd37da75f5cb7d96, 0xd37db75b5db7d96, 0xd37db75f5db7d96, 0xd37fa75b5cbfd96, 0xd37fa75f5cbfd96, 0xd37fb75b5dbfd96, 0xd37fb75f5dbfd96]
    0x1818181919191919191918181819191919191919181818191919191919191818181919191919191918181819191919191919181818191919191919191818181829292929292918181818292929292929 (by decide +kernel)

private def b60_212 : Batch 60 :=
  batch 60 [0xd72de65b4cf69d6, 0xd72de65f4cf69d6, 0xd72df65b4df69d6, 0xd72df65f4df69d6, 0xd72fe65b4cfe9d6, 0xd72fe65f4cfe9d6, 0xd72ff65b4dfe9d6, 0xd72ff65f4dfe9d6]
    0x3c3c3c3c191919191919282828282819191919193c3c3c3c191919191919181818181819191919193c3c3c3c3c1919191919181818181819191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_213 : Batch 60 :=
  batch 60 [0xd73de75b5cf79d6, 0xd73de75f5cf79d6, 0xd73df75b5df79d6, 0xd73df75f5df79d6, 0xd73fe75b5cff9d6, 0xd73fe75f5cff9d6, 0xd73ff75b5dff9d6, 0xd73ff75f5dff9d6]
    0x3c3c1919191919191919282828191919191919193c3c1919191919191919181818183d3d3d3d3d3d28282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_214 : Batch 60 :=
  batch 60 [0xd76de65b4cf6dd6, 0xd76de65f4cf6dd6, 0xd76df65b4df6dd6, 0xd76df65f4df6dd6, 0xd76fe65b4cfedd6, 0xd76fe65f4cfedd6, 0xd76ff65b4dfedd6, 0xd76ff65f4dfedd6]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c1919191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_215 : Batch 60 :=
  batch 60 [0xd77de75b5cf7dd6, 0xd77de75f5cf7dd6, 0xd77df75b5df7dd6, 0xd77df75f5df7dd6, 0xd77fe75b5cffdd6, 0xd77fe75f5cffdd6, 0xd77ff75b5dffdd6, 0xd77ff75f5dffdd6]
    0x1819191919191919191918183d3d3d3d3d3d3d3d3c3c19191919191919191818183d3d3d3d3d3d3d1819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_216 : Batch 60 :=
  batch 60 [0xdb2da6db6cb69b6, 0xdb2da6df6cb69b6, 0xdb2db6db6db69b6, 0xdb2db6df6db69b6, 0xdb2fa6db6cbe9b6, 0xdb2fa6df6cbe9b6, 0xdb2fb6db6dbe9b6, 0xdb2fb6df6dbe9b6]
    0x3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_217 : Batch 60 :=
  batch 60 [0xdb3da7db7cb79b6, 0xdb3da7df7cb79b6, 0xdb3db7db7db79b6, 0xdb3db7df7db79b6, 0xdb3fa7db7cbf9b6, 0xdb3fa7df7cbf9b6, 0xdb3fb7db7dbf9b6, 0xdb3fb7df7dbf9b6]
    0x1818181919191919191918181819191919191919181818191919191919191818181829191919191918181819191919191919181818191919191919191818181919191919191918181818292929292929 (by decide +kernel)

private def b60_218 : Batch 60 :=
  batch 60 [0xdb6da6db6cb6db6, 0xdb6da6df6cb6db6, 0xdb6db6db6db6db6, 0xdb6db6df6db6db6, 0xdb6fa6db6cbedb6, 0xdb6fa6df6cbedb6, 0xdb6fb6db6dbedb6, 0xdb6fb6df6dbedb6]
    0x3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c19191919191918181818183d3d3d3d3d3c3c3c3c3c3c19191919181818181818181819193c3c3c3c3c3c1919191918181818181818181919 (by decide +kernel)

private def b60_219 : Batch 60 :=
  batch 60 [0xdb7da7db7cb7db6, 0xdb7da7df7cb7db6, 0xdb7db7db7db7db6, 0xdb7db7df7db7db6, 0xdb7fa7db7cbfdb6, 0xdb7fa7df7cbfdb6, 0xdb7fb7db7dbfdb6, 0xdb7fb7df7dbfdb6]
    0x1818181919191919191918181819191919191919181818191919191919191818181919191919191918181819191919191919181818191919191919191818181919191919191918181819191919191919 (by decide +kernel)

private def b60_220 : Batch 60 :=
  batch 60 [0xdf2de6db6cf69f6, 0xdf2de6df6cf69f6, 0xdf2df6db6df69f6, 0xdf2df6df6df69f6, 0xdf2fe6db6cfe9f6, 0xdf2fe6df6cfe9f6, 0xdf2ff6db6dfe9f6, 0xdf2ff6df6dfe9f6]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c1919191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_221 : Batch 60 :=
  batch 60 [0xdf3de7db7cf79f6, 0xdf3de7df7cf79f6, 0xdf3df7db7df79f6, 0xdf3df7df7df79f6, 0xdf3fe7db7cff9f6, 0xdf3fe7df7cff9f6, 0xdf3ff7db7dff9f6, 0xdf3ff7df7dff9f6]
    0x1819191919191919191918183d3d3d3d3d3d3d3d183c1919191919191919181818182929292929291819191919191919191918183d3d3d3d3d3d3d3d3c3c191919191919191918181818292929292929 (by decide +kernel)

private def b60_222 : Batch 60 :=
  batch 60 [0xdf6de6db6cf6df6, 0xdf6de6df6cf6df6, 0xdf6df6db6df6df6, 0xdf6df6df6df6df6, 0xdf6fe6db6cfedf6, 0xdf6fe6df6cfedf6, 0xdf6ff6db6dfedf6, 0xdf6ff6df6dfedf6]
    0x3c3c3c3c191919191919181818182819191919193c3c3c3c1919191919191818181818191919191918181818181919191919181818181819191919191818181818191919191918181818181919191919 (by decide +kernel)

private def b60_223 : Batch 60 :=
  batch 60 [0xdf7de7db7cf7df6, 0xdf7de7df7cf7df6, 0xdf7df7db7df7df6, 0xdf7df7df7df7df6, 0xdf7fe7db7cffdf6, 0xdf7fe7df7cffdf6, 0xdf7ff7db7dffdf6, 0xdf7ff7df7dffdf6]
    0x1819191919191919191918183d3d3d3d3d3d3d3d1829292929292929292918183d3d3d3d3d3d3d3d1819191919191919191918183d3d3d3d3d3d3d3d1829292929292929292918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_224 : Batch 60 :=
  batch 60 [0xe2acae6acea6a8e, 0xe2acae6ecea6a8e, 0xe2acbe6acfa6a8e, 0xe2acbe6ecfa6a8e, 0xe2aeae6aceaea8e, 0xe2aeae6eceaea8e, 0xe2aebe6acfaea8e, 0xe2aebe6ecfaea8e]
    0x1818181818191919191918181818181919191919181818181818181919191818181818181819191918181818181919191919181818181819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_225 : Batch 60 :=
  batch 60 [0xe2bcaf6adea7a8e, 0xe2bcaf6edea7a8e, 0xe2bcbf6adfa7a8e, 0xe2bcbf6edfa7a8e, 0xe2beaf6adeafa8e, 0xe2beaf6edeafa8e, 0xe2bebf6adfafa8e, 0xe2bebf6edfafa8e]
    0x282828191919191919192828281919191919191918181819191919191919181818183d3d3d3d3d3d18181819191919191919181818191919191919193c3c3c3c3c292929292918181818182829292929 (by decide +kernel)

private def b60_226 : Batch 60 :=
  batch 60 [0xe2ecae6acea6e8e, 0xe2ecae6ecea6e8e, 0xe2ecbe6acfa6e8e, 0xe2ecbe6ecfa6e8e, 0xe2eeae6aceaee8e, 0xe2eeae6eceaee8e, 0xe2eebe6acfaee8e, 0xe2eebe6ecfaee8e]
    0x2828282819191919191918181818181919191919181818181818181919191818181818181819191928282828191919191919181818181819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_227 : Batch 60 :=
  batch 60 [0xe2fcaf6adea7e8e, 0xe2fcaf6edea7e8e, 0xe2fcbf6adfa7e8e, 0xe2fcbf6edfa7e8e, 0xe2feaf6adeafe8e, 0xe2feaf6edeafe8e, 0xe2febf6adfafe8e, 0xe2febf6edfafe8e]
    0x1818191919191919191918183d3d3d3d3d3d3d3d18181919191919191919181818292929292929291818191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_228 : Batch 60 :=
  batch 60 [0xe6acee6acee6ace, 0xe6acee6ecee6ace, 0xe6acfe6acfe6ace, 0xe6acfe6ecfe6ace, 0xe6aeee6aceeeace, 0xe6aeee6eceeeace, 0xe6aefe6acfeeace, 0xe6aefe6ecfeeace]
    0x2828282819191919191928282828191919191919181818181818181919191818181818181819191928282828191919191919282828281919191919193c3c3c3c3c3c3c19191918181818181818191919 (by decide +kernel)

private def b60_229 : Batch 60 :=
  batch 60 [0xe6bcef6adee7ace, 0xe6bcef6edee7ace, 0xe6bcff6adfe7ace, 0xe6bcff6edfe7ace, 0xe6beef6adeeface, 0xe6beef6edeeface, 0xe6beff6adfeface, 0xe6beff6edfeface]
    0x181819191919191919191818181919191919191918182929292929292929181818183d3d3d3d3d3d2828281919191919191928282819191919191919181818183c292929292918181818181829292929 (by decide +kernel)

private def b60_230 : Batch 60 :=
  batch 60 [0xe6ecee6acee6ece, 0xe6ecee6ecee6ece, 0xe6ecfe6acfe6ece, 0xe6ecfe6ecfe6ece, 0xe6eeee6aceeeece, 0xe6eeee6eceeeece, 0xe6eefe6acfeeece, 0xe6eefe6ecfeeece]
    0x2828282819191919191928282828191919191919181818181818181919191818181818181819191928282828191919191919282828281919191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_231 : Batch 60 :=
  batch 60 [0xe6fcef6adee7ece, 0xe6fcef6edee7ece, 0xe6fcff6adfe7ece, 0xe6fcff6edfe7ece, 0xe6feef6adeefece, 0xe6feef6edeefece, 0xe6feff6adfefece, 0xe6feff6edfefece]
    0x1818191919191919191928283d3d3d3d3d3d3d3d18181919191919191919181818292929292929291818191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_232 : Batch 60 :=
  batch 60 [0xeaacaeeaeea6aae, 0xeaacaeeeeea6aae, 0xeaacbeeaefa6aae, 0xeaacbeeeefa6aae, 0xeaaeaeeaeeaeaae, 0xeaaeaeeeeeaeaae, 0xeaaebeeaefaeaae, 0xeaaebeeeefaeaae]
    0x1818181818191919191918181818181919191919181818181818181919191818181818181819191918181818181919191919181818181819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_233 : Batch 60 :=
  batch 60 [0xeabcafeafea7aae, 0xeabcafeefea7aae, 0xeabcbfeaffa7aae, 0xeabcbfeeffa7aae, 0xeabeafeafeafaae, 0xeabeafeefeafaae, 0xeabebfeaffafaae, 0xeabebfeeffafaae]
    0x18181819191919191919181818191919191919191818181919191919191918181818292929292929181818191919191919191818181919191919191928282819191919191919282828283d3d3d3d3d3d (by decide +kernel)

private def b60_234 : Batch 60 :=
  batch 60 [0xeaecaeeaeea6eae, 0xeaecaeeeeea6eae, 0xeaecbeeaefa6eae, 0xeaecbeeeefa6eae, 0xeaeeaeeaeeaeeae, 0xeaeeaeeeeeaeeae, 0xeaeebeeaefaeeae, 0xeaeebeeeefaeeae]
    0x2828282819191919191918181818181919191919181818181818181919191818181818181819191928282828191919191919181818181819191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_235 : Batch 60 :=
  batch 60 [0xeafcafeafea7eae, 0xeafcafeefea7eae, 0xeafcbfeaffa7eae, 0xeafcbfeeffa7eae, 0xeafeafeafeafeae, 0xeafeafeefeafeae, 0xeafebfeaffafeae, 0xeafebfeeffafeae]
    0x181819191919191919191818191919191919191918181919191919191919181819191919191919191818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_236 : Batch 60 :=
  batch 60 [0xeeaceeeaeee6aee, 0xeeaceeeeeee6aee, 0xeeacfeeaefe6aee, 0xeeacfeeeefe6aee, 0xeeaeeeeaeeeeaee, 0xeeaeeeeeeeeeaee, 0xeeaefeeaefeeaee, 0xeeaefeeeefeeaee]
    0x2828282819191919191928282828191919191919181818181818181919191818181818181819191928282828191919191919282828281919191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_237 : Batch 60 :=
  batch 60 [0xeebcefeafee7aee, 0xeebcefeefee7aee, 0xeebcffeaffe7aee, 0xeebcffeeffe7aee, 0xeebeefeafeefaee, 0xeebeefeefeefaee, 0xeebeffeaffefaee, 0xeebeffeeffefaee]
    0x181819191919191919191818191919191919191918181919191919191919181818182929292929291818191919191919191928283d3d3d3d3d3d3d3d1818191919191919191928282828292929292929 (by decide +kernel)

private def b60_238 : Batch 60 :=
  batch 60 [0xeeeceeeaeee6eee, 0xeeeceeeeeee6eee, 0xeeecfeeaefe6eee, 0xeeecfeeeefe6eee, 0xeeeeeeeaeeeeeee, 0xeeeeeeeeeeeeeee, 0xeeeefeeaefeeeee, 0xeeeefeeeefeeeee]
    0x2828282819191919191928282828191919191919181818181818181919191818181818181819191928282828191919191919282828281919191919191818181818181819191918181818181818191919 (by decide +kernel)

private def b60_239 : Batch 60 :=
  batch 60 [0xeefcefeafee7eee, 0xeefcefeefee7eee, 0xeefcffeaffe7eee, 0xeefcffeeffe7eee, 0xeefeefeafeefeee, 0xeefeefeefeefeee, 0xeefeffeaffefeee, 0xeefeffeeffefeee]
    0x181819191919191919191818191919191919191918181919191919191919181819191919191919191818191919191919191918183d3d3d3d3d3d3d3d1818191919191919191918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_240 : Batch 60 :=
  batch 60 [0xf3adae7bceb6b9e, 0xf3adae7fceb6b9e, 0xf3adbe7bcfb6b9e, 0xf3adbe7fcfb6b9e, 0xf3afae7bcebeb9e, 0xf3afae7fcebeb9e, 0xf3afbe7bcfbeb9e, 0xf3afbe7fcfbeb9e]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_241 : Batch 60 :=
  batch 60 [0xf3bdaf7bdeb7b9e, 0xf3bdaf7fdeb7b9e, 0xf3bdbf7bdfb7b9e, 0xf3bdbf7fdfb7b9e, 0xf3bfaf7bdebfb9e, 0xf3bfaf7fdebfb9e, 0xf3bfbf7bdfbfb9e, 0xf3bfbf7fdfbfb9e]
    0x3c3c1919191919191919282828191919191919193c3c1919191919191919181818183d3d3d3d3d3d28282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_242 : Batch 60 :=
  batch 60 [0xf3edae7bceb6f9e, 0xf3edae7fceb6f9e, 0xf3edbe7bcfb6f9e, 0xf3edbe7fcfb6f9e, 0xf3efae7bcebef9e, 0xf3efae7fcebef9e, 0xf3efbe7bcfbef9e, 0xf3efbe7fcfbef9e]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c29292929292918181818181919191919 (by decide +kernel)

private def b60_243 : Batch 60 :=
  batch 60 [0xf3fdaf7bdeb7f9e, 0xf3fdaf7fdeb7f9e, 0xf3fdbf7bdfb7f9e, 0xf3fdbf7fdfb7f9e, 0xf3ffaf7bdebff9e, 0xf3ffaf7fdebff9e, 0xf3ffbf7bdfbff9e, 0xf3ffbf7fdfbff9e]
    0x1819191919191919191918183d3d3d3d3d3d3d3d3c3c19191919191919191818183d3d3d3d3d3d3d3c19191919191919191918183d3d3d3d3d3d3d3d3c3c3c3c29292929292918181818292929292929 (by decide +kernel)

private def b60_244 : Batch 60 :=
  batch 60 [0xf7adee7bcef6bde, 0xf7adee7fcef6bde, 0xf7adfe7bcff6bde, 0xf7adfe7fcff6bde, 0xf7afee7bcefebde, 0xf7afee7fcefebde, 0xf7affe7bcffebde, 0xf7affe7fcffebde]
    0x3c3c3c19191919191919282828191919191919193c3c3c19191919191919181818183d3d3d3d3d3d28282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_245 : Batch 60 :=
  batch 60 [0xf7bdef7bdef7bde, 0xf7bdef7fdef7bde, 0xf7bdff7bdff7bde, 0xf7bdff7fdff7bde, 0xf7bfef7bdeffbde, 0xf7bfef7fdeffbde, 0xf7bfff7bdfffbde, 0xf7bfff7fdfffbde]
    0x3c3c1919191919191919282828191919191919193c3c1919191919191919181818183d3d3d3d3d3d28282819191919191919282828191919191919193c3c3c3c3c191919191918181818181829292929 (by decide +kernel)

private def b60_246 : Batch 60 :=
  batch 60 [0xf7edee7bcef6fde, 0xf7edee7fcef6fde, 0xf7edfe7bcff6fde, 0xf7edfe7fcff6fde, 0xf7efee7bcefefde, 0xf7efee7fcefefde, 0xf7effe7bcffefde, 0xf7effe7fcffefde]
    0x28282819191919191919181818191919191919193c3c3c191919191919191818181919191919191918181819191919191919282828191919191919191818181829292929292918181818292929292929 (by decide +kernel)

private def b60_247 : Batch 60 :=
  batch 60 [0xf7fdef7bdef7fde, 0xf7fdef7fdef7fde, 0xf7fdff7bdff7fde, 0xf7fdff7fdff7fde, 0xf7ffef7bdefffde, 0xf7ffef7fdefffde, 0xf7ffff7bdffffde, 0xf7ffff7fdffffde]
    0x2819191919191919191918183d3d3d3d3d3d3d3d3c3c19191919191919191818183d3d3d3d3d3d3d2819191919191919191918183d3d3d3d3d3d3d3d1818181829292929292918181818292929292929 (by decide +kernel)

private def b60_248 : Batch 60 :=
  batch 60 [0xfbadaefbeeb6bbe, 0xfbadaeffeeb6bbe, 0xfbadbefbefb6bbe, 0xfbadbeffefb6bbe, 0xfbafaefbeebebbe, 0xfbafaeffeebebbe, 0xfbafbefbefbebbe, 0xfbafbeffefbebbe]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c19191919191918181818181919191919 (by decide +kernel)

private def b60_249 : Batch 60 :=
  batch 60 [0xfbbdaffbfeb7bbe, 0xfbbdaffffeb7bbe, 0xfbbdbffbffb7bbe, 0xfbbdbfffffb7bbe, 0xfbbfaffbfebfbbe, 0xfbbfaffffebfbbe, 0xfbbfbffbffbfbbe, 0xfbbfbfffffbfbbe]
    0x18191919191919191919181919191919191919193c3c1919191919191919181818182929292929291819191919191919191928183d3d3d3d3d3d3d3d3c3c191919191919191918181818292929292929 (by decide +kernel)

private def b60_250 : Batch 60 :=
  batch 60 [0xfbedaefbeeb6fbe, 0xfbedaeffeeb6fbe, 0xfbedbefbefb6fbe, 0xfbedbeffefb6fbe, 0xfbefaefbeebefbe, 0xfbefaeffeebefbe, 0xfbefbefbefbefbe, 0xfbefbeffefbefbe]
    0x3c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c191919191919181818181819191919193c3c3c3c19191919191918181818181919191919 (by decide +kernel)

private def b60_251 : Batch 60 :=
  batch 60 [0xfbfdaffbfeb7fbe, 0xfbfdaffffeb7fbe, 0xfbfdbffbffb7fbe, 0xfbfdbfffffb7fbe, 0xfbffaffbfebffbe, 0xfbffaffffebffbe, 0xfbffbffbffbffbe, 0xfbffbfffffbffbe]
    0x18191919191919191919181919191919191919193c292929292929292929182929292929292929291819191919191919191918183d3d3d3d3d3d3d3d1829292929292929292918183d3d3d3d3d3d3d3d (by decide +kernel)

private def b60_252 : Batch 60 :=
  batch 60 [0xffadeefbeef6bfe, 0xffadeeffeef6bfe, 0xffadfefbeff6bfe, 0xffadfeffeff6bfe, 0xffafeefbeefebfe, 0xffafeeffeefebfe, 0xffaffefbeffebfe, 0xffaffeffeffebfe]
    0x18181819191919191919181818191919191919191818181919191919191918181818292929292929181818191919191919191818181919191919191918183c1919191919191918181818292929292929 (by decide +kernel)

private def b60_253 : Batch 60 :=
  batch 60 [0xffbdeffbfef7bfe, 0xffbdeffffef7bfe, 0xffbdfffbfff7bfe, 0xffbdfffffff7bfe, 0xffbfeffbfeffbfe, 0xffbfeffffeffbfe, 0xffbffffbffffbfe, 0xffbfffffffffbfe]
    0x28191919191919191919281919191919191919193c3c1919191919191919181818182929292929293c19191919191919191918183d3d3d3d3d3d3d3d3c3c191919191919191918181818292929292929 (by decide +kernel)

private def b60_254 : Batch 60 :=
  batch 60 [0xffedeefbeef6ffe, 0xffedeeffeef6ffe, 0xffedfefbeff6ffe, 0xffedfeffeff6ffe, 0xffefeefbeefeffe, 0xffefeeffeefeffe, 0xffeffefbeffeffe, 0xffeffeffeffeffe]
    0x18181819191919191919181818191919191919191818181919191919191918181819191919191919181818191919191919191818181919191919191918183c1919191919191918181819191919191919 (by decide +kernel)

private def b60_255 : Batch 60 :=
  batch 60 [0xfffdeffbfef7ffe, 0xfffdeffffef7ffe, 0xfffdfffbfff7ffe, 0xfffdfffffff7ffe, 0xffffeffbfeffffe, 0xffffeffffeffffe, 0xfffffffbffffffe, 0xffffffffffffffe]
    0x191919191919191919193d3d3d3d3d3d3d3d3d3d18292929292929292929182929292929292929293c19191919191919191918183d3d3d3d3d3d3d3d1829292929292929292918183d3d3d3d3d3d3d3d (by decide +kernel)

private theorem order60 (A B : Finset (ZMod 60)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b60_0, b60_1, b60_2, b60_3, b60_4, b60_5, b60_6, b60_7,
    b60_8, b60_9, b60_10, b60_11, b60_12, b60_13, b60_14, b60_15,
    b60_16, b60_17, b60_18, b60_19, b60_20, b60_21, b60_22, b60_23,
    b60_24, b60_25, b60_26, b60_27, b60_28, b60_29, b60_30, b60_31,
    b60_32, b60_33, b60_34, b60_35, b60_36, b60_37, b60_38, b60_39,
    b60_40, b60_41, b60_42, b60_43, b60_44, b60_45, b60_46, b60_47,
    b60_48, b60_49, b60_50, b60_51, b60_52, b60_53, b60_54, b60_55,
    b60_56, b60_57, b60_58, b60_59, b60_60, b60_61, b60_62, b60_63,
    b60_64, b60_65, b60_66, b60_67, b60_68, b60_69, b60_70, b60_71,
    b60_72, b60_73, b60_74, b60_75, b60_76, b60_77, b60_78, b60_79,
    b60_80, b60_81, b60_82, b60_83, b60_84, b60_85, b60_86, b60_87,
    b60_88, b60_89, b60_90, b60_91, b60_92, b60_93, b60_94, b60_95,
    b60_96, b60_97, b60_98, b60_99, b60_100, b60_101, b60_102, b60_103,
    b60_104, b60_105, b60_106, b60_107, b60_108, b60_109, b60_110, b60_111,
    b60_112, b60_113, b60_114, b60_115, b60_116, b60_117, b60_118, b60_119,
    b60_120, b60_121, b60_122, b60_123, b60_124, b60_125, b60_126, b60_127,
    b60_128, b60_129, b60_130, b60_131, b60_132, b60_133, b60_134, b60_135,
    b60_136, b60_137, b60_138, b60_139, b60_140, b60_141, b60_142, b60_143,
    b60_144, b60_145, b60_146, b60_147, b60_148, b60_149, b60_150, b60_151,
    b60_152, b60_153, b60_154, b60_155, b60_156, b60_157, b60_158, b60_159,
    b60_160, b60_161, b60_162, b60_163, b60_164, b60_165, b60_166, b60_167,
    b60_168, b60_169, b60_170, b60_171, b60_172, b60_173, b60_174, b60_175,
    b60_176, b60_177, b60_178, b60_179, b60_180, b60_181, b60_182, b60_183,
    b60_184, b60_185, b60_186, b60_187, b60_188, b60_189, b60_190, b60_191,
    b60_192, b60_193, b60_194, b60_195, b60_196, b60_197, b60_198, b60_199,
    b60_200, b60_201, b60_202, b60_203, b60_204, b60_205, b60_206, b60_207,
    b60_208, b60_209, b60_210, b60_211, b60_212, b60_213, b60_214, b60_215,
    b60_216, b60_217, b60_218, b60_219, b60_220, b60_221, b60_222, b60_223,
    b60_224, b60_225, b60_226, b60_227, b60_228, b60_229, b60_230, b60_231,
    b60_232, b60_233, b60_234, b60_235, b60_236, b60_237, b60_238, b60_239,
    b60_240, b60_241, b60_242, b60_243, b60_244, b60_245, b60_246, b60_247,
    b60_248, b60_249, b60_250, b60_251, b60_252, b60_253, b60_254, b60_255] (by decide +kernel) A B

private def b61_0 : Batch 61 :=
  batch 61 [0x0, 0x1ffffffffffffffe]
    0x0 (by decide +kernel)

private theorem order61 (A B : Finset (ZMod 61)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b61_0] (by decide +kernel) A B

private def b62_0 : Batch 62 :=
  batch 62 [0x0, 0x80000000, 0x1555555555555554, 0x15555555d5555554, 0x2aaaaaaa2aaaaaaa, 0x2aaaaaaaaaaaaaaa, 0x3fffffff7ffffffe, 0x3ffffffffffffffe]
    0x5053f3f04050405040504053e3e0404 (by decide +kernel)

private theorem order62 (A B : Finset (ZMod 62)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b62_0] (by decide +kernel) A B

private def b63_0 : Batch 63 :=
  batch 63 [0x0, 0x40000200000, 0x40201008040200, 0x40241008240200, 0x102000810004080, 0x102040810204080, 0x142201818044280, 0x142241818244280]
    0x2a2a1313121212132a2a13131212122b12121213121212132a2a2a2a12121212 (by decide +kernel)

private def b63_1 : Batch 63 :=
  batch 63 [0x1209008241009048, 0x1209048241209048, 0x1249209249049248, 0x1249249249249248, 0x130b008a5100d0c8, 0x130b048a5120d0c8, 0x134b209a5904d2c8, 0x134b249a5924d2c8]
    0x1213131312122b2b2a2a1313121212131213131312122b2b1212121312121213 (by decide +kernel)

private def b63_2 : Batch 63 :=
  batch 63 [0x6cb4db65a6db2d36, 0x6cb4df65a6fb2d36, 0x6cf4fb75aedf2f36, 0x6cf4ff75aeff2f36, 0x6db6db6db6db6db6, 0x6db6df6db6fb6db6, 0x6df6fb7dbedf6fb6, 0x6df6ff7dbeff6fb6]
    0x12131313121313132a2a1313121212131213131312122b2b2a2a131312121213 (by decide +kernel)

private def b63_3 : Batch 63 :=
  batch 63 [0x7ebddbe7e7dbbd7e, 0x7ebddfe7e7fbbd7e, 0x7efdfbf7efdfbf7e, 0x7efdfff7efffbf7e, 0x7fbfdbeff7dbfdfe, 0x7fbfdfeff7fbfdfe, 0x7ffffbffffdffffe, 0x7ffffffffffffffe]
    0x131313132b2b2b2b12131313121313132a13131312122b2b1213131312122b2b (by decide +kernel)

private theorem order63 (A B : Finset (ZMod 63)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b63_0, b63_1, b63_2, b63_3] (by decide +kernel) A B

private def b64_0 : Batch 64 :=
  batch 64 [0x0, 0x100000000, 0x1000000010000, 0x1000100010000, 0x100010001000100, 0x100010101000100, 0x101010001010100, 0x101010101010100]
    0x40404041414040404141404040404140404040414040404041404040404140404040404040404040 (by decide +kernel)

private def b64_1 : Batch 64 :=
  batch 64 [0x1010101010101010, 0x1010101110101010, 0x1011101010111010, 0x1011101110111010, 0x1110111011101110, 0x1110111111101110, 0x1111111011111110, 0x1111111111111110]
    0x40404141414040414141404040414140404041414040404141404040414140404040414040404041 (by decide +kernel)

private def b64_2 : Batch 64 :=
  batch 64 [0x4444444444444444, 0x4444444544444444, 0x4445444444454444, 0x4445444544454444, 0x4544454445444544, 0x4544454545444544, 0x4545454445454544, 0x4545454545454544]
    0x40404141414040414141404040414140404041414040404141404040414140404040414040404041 (by decide +kernel)

private def b64_3 : Batch 64 :=
  batch 64 [0x5454545454545454, 0x5454545554545454, 0x5455545454555454, 0x5455545554555454, 0x5554555455545554, 0x5554555555545554, 0x5555555455555554, 0x5555555555555554]
    0x40414141414041414141404041414140404141414040414141404041414140404041414040404141 (by decide +kernel)

private def b64_4 : Batch 64 :=
  batch 64 [0xaaaaaaaaaaaaaaaa, 0xaaaaaaabaaaaaaaa, 0xaaabaaaaaaabaaaa, 0xaaabaaabaaabaaaa, 0xabaaabaaabaaabaa, 0xabaaabababaaabaa, 0xabababaaabababaa, 0xabababababababaa]
    0x40404141414040414141404040414140404041414040404141404040414140404040414040404041 (by decide +kernel)

private def b64_5 : Batch 64 :=
  batch 64 [0xbabababababababa, 0xbabababbbabababa, 0xbabbbabababbbaba, 0xbabbbabbbabbbaba, 0xbbbabbbabbbabbba, 0xbbbabbbbbbbabbba, 0xbbbbbbbabbbbbbba, 0xbbbbbbbbbbbbbbba]
    0x40414141414041414141404041414140404141414040414141404041414140404041414040404141 (by decide +kernel)

private def b64_6 : Batch 64 :=
  batch 64 [0xeeeeeeeeeeeeeeee, 0xeeeeeeefeeeeeeee, 0xeeefeeeeeeefeeee, 0xeeefeeefeeefeeee, 0xefeeefeeefeeefee, 0xefeeefefefeeefee, 0xefefefeeefefefee, 0xefefefefefefefee]
    0x40414141414041414141404041414140404141414040414141404041414140404041414040404141 (by decide +kernel)

private def b64_7 : Batch 64 :=
  batch 64 [0xfefefefefefefefe, 0xfefefefffefefefe, 0xfefffefefefffefe, 0xfefffefffefffefe, 0xfffefffefffefffe, 0xfffefffffffefffe, 0xfffffffefffffffe, 0xfffffffffffffffe]
    0x41414141414141414141404141414140414141414041414141404141414140404141414040414141 (by decide +kernel)

private theorem order64 (A B : Finset (ZMod 64)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b64_0, b64_1, b64_2, b64_3, b64_4, b64_5, b64_6, b64_7] (by decide +kernel) A B

private def b65_0 : Batch 65 :=
  batch 65 [0x0, 0x10008004002000, 0x1084210842108420, 0x109421884610a420, 0x1ef6bde77b9ef5bde, 0x1ef7bdef7bdef7bde, 0x1ffefff7ffbffdffe, 0x1fffffffffffffffe]
    0xb0b1b1b0a0b0a0b0a0b0a0b1a1a0a0a (by decide +kernel)

private theorem order65 (A B : Finset (ZMod 65)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b65_0] (by decide +kernel) A B

private def b66_0 : Batch 66 :=
  batch 66 [0x0, 0x200000000, 0x100000400000, 0x100200400000, 0x80000000000800, 0x80000200000800, 0x80100000400800, 0x80100200400800]
    0x2c2c2c2c0d0d0c0c0c0c43430c0c0c0c0c2d0c0c0c0c0c2d2c2c2c2c2c0d2c2c2c2c2c0d4242424242420c0c0c0c0c0c (by decide +kernel)

private def b66_1 : Batch 66 :=
  batch 66 [0x1041041041041040, 0x1041041241041040, 0x1041141041441040, 0x1041141241441040, 0x10c1041041041840, 0x10c1041241041840, 0x10c1141041441840, 0x10c1141241441840]
    0xc0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d (by decide +kernel)

private def b66_2 : Batch 66 :=
  batch 66 [0x8208208008208208, 0x8208208208208208, 0x8208308008608208, 0x8208308208608208, 0x8288208008208a08, 0x8288208208208a08, 0x8288308008608a08, 0x8288308208608a08]
    0x2c2c2c2c0d0d0c0c0c0c43430c0c0c0c0c0d0c0c0c0c0c0d2c2c2c2c2c0d2c2c2c2c2c430c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b66_3 : Batch 66 :=
  batch 66 [0x9249249049249248, 0x9249249249249248, 0x9249349049649248, 0x9249349249649248, 0x92c9249049249a48, 0x92c9249249249a48, 0x92c9349049649a48, 0x92c9349249649a48]
    0xc0c0d0d0d0d0c0c434343430c0c0d0d0d0d0c0c434343430c0c0d0d0d0d0c0c434343430c0c0d0d0d0d0c0c43434343 (by decide +kernel)

private def b66_4 : Batch 66 :=
  batch 66 [0x14514414514114514, 0x14514414714114514, 0x14514514514514514, 0x14514514714514514, 0x14594414514114d14, 0x14594414714114d14, 0x14594514514514d14, 0x14594514714514d14]
    0x2c2c2c2c0d0d0c0c0c0c0d0d0c0c0c0c2d2d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b66_5 : Batch 66 :=
  batch 66 [0x15555455555155554, 0x15555455755155554, 0x15555555555555554, 0x15555555755555554, 0x155d5455555155d54, 0x155d5455755155d54, 0x155d5555555555d54, 0x155d5555755555d54]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c2d2d2d2d0c0c2d2d2d2d0c0d0d0d0d0d0c0d0d0d0d0d0c0c2d2d2d2d0c0c2d2d2d2d (by decide +kernel)

private def b66_6 : Batch 66 :=
  batch 66 [0x1c71c61c51c31c71c, 0x1c71c61c71c31c71c, 0x1c71c71c51c71c71c, 0x1c71c71c71c71c71c, 0x1c79c61c51c31cf1c, 0x1c79c61c71c31cf1c, 0x1c79c71c51c71cf1c, 0x1c79c71c71c71cf1c]
    0x2c2c2c2c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0d0d (by decide +kernel)

private def b66_7 : Batch 66 :=
  batch 66 [0x1d75d65d55d35d75c, 0x1d75d65d75d35d75c, 0x1d75d75d55d75d75c, 0x1d75d75d75d75d75c, 0x1d7dd65d55d35df5c, 0x1d7dd65d75d35df5c, 0x1d7dd75d55d75df5c, 0x1d7dd75d75d75df5c]
    0xc0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0d0d0d0d0d0c0d0d0d0d0d0c0c0d0d0d0d0c0c2d2d2d2d (by decide +kernel)

private def b66_8 : Batch 66 :=
  batch 66 [0x228228a28a28a20a2, 0x228228a2aa28a20a2, 0x228229a28a2ca20a2, 0x228229a2aa2ca20a2, 0x228a28a28a28a28a2, 0x228a28a2aa28a28a2, 0x228a29a28a2ca28a2, 0x228a29a2aa2ca28a2]
    0x2c2c2c2c0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d0c0c0c0c0d0d0c0c0c0c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b66_9 : Batch 66 :=
  batch 66 [0x238638e38e38e30e2, 0x238638e3ae38e30e2, 0x238639e38e3ce30e2, 0x238639e3ae3ce30e2, 0x238e38e38e38e38e2, 0x238e38e3ae38e38e2, 0x238e39e38e3ce38e2, 0x238e39e3ae3ce38e2]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c2d2d2d2d (by decide +kernel)

private def b66_10 : Batch 66 :=
  batch 66 [0x2aa2aaaa8aaaaa2aa, 0x2aa2aaaaaaaaaa2aa, 0x2aa2abaa8aaeaa2aa, 0x2aa2abaaaaaeaa2aa, 0x2aaaaaaa8aaaaaaaa, 0x2aaaaaaaaaaaaaaaa, 0x2aaaabaa8aaeaaaaa, 0x2aaaabaaaaaeaaaaa]
    0x2c2c2c2c0d0d2c2c2c2c0d0d0c0c0c0c0c0d0c0c0c0c0c0d2c2c2c2c0d0d2c2c2c2c0d0d0c0c0c0c0c0d0c0c0c0c0c0d (by decide +kernel)

private def b66_11 : Batch 66 :=
  batch 66 [0x2ba6baeb8ebaeb2ea, 0x2ba6baebaebaeb2ea, 0x2ba6bbeb8ebeeb2ea, 0x2ba6bbebaebeeb2ea, 0x2baebaeb8ebaebaea, 0x2baebaebaebaebaea, 0x2baebbeb8ebeebaea, 0x2baebbebaebeebaea]
    0xc0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d0c0c0d0d0d0d2c2c0d0d0d0d0c0c0d0d0d0d0c0c2d2d2d2d (by decide +kernel)

private def b66_12 : Batch 66 :=
  batch 66 [0x36d36cb6db69b65b6, 0x36d36cb6fb69b65b6, 0x36d36db6db6db65b6, 0x36d36db6fb6db65b6, 0x36db6cb6db69b6db6, 0x36db6cb6fb69b6db6, 0x36db6db6db6db6db6, 0x36db6db6fb6db6db6]
    0x424242420d0d0c0c0c0c0d0d424242420d0d0c0c0c0c0d0d424242420d0d0c0c0c0c0d0d424242420d0d0c0c0c0c0d0d (by decide +kernel)

private def b66_13 : Batch 66 :=
  batch 66 [0x37d77cf7df79f75f6, 0x37d77cf7ff79f75f6, 0x37d77df7df7df75f6, 0x37d77df7ff7df75f6, 0x37df7cf7df79f7df6, 0x37df7cf7ff79f7df6, 0x37df7df7df7df7df6, 0x37df7df7ff7df7df6]
    0xc0d0d0d0d0d0c0d0d0d0d0d422d2d2d2d2d0c2d2d2d2d2d0c0d0d0d0d0d0c0d0d0d0d0d42420d0d0d0d0c0c2d2d2d2d (by decide +kernel)

private def b66_14 : Batch 66 :=
  batch 66 [0x3ef3eebedbebbe7be, 0x3ef3eebefbebbe7be, 0x3ef3efbedbefbe7be, 0x3ef3efbefbefbe7be, 0x3efbeebedbebbefbe, 0x3efbeebefbebbefbe, 0x3efbefbedbefbefbe, 0x3efbefbefbefbefbe]
    0xc0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d0c0c0c0d0d0d (by decide +kernel)

private def b66_15 : Batch 66 :=
  batch 66 [0x3ff7feffdffbff7fe, 0x3ff7fefffffbff7fe, 0x3ff7ffffdfffff7fe, 0x3ff7ffffffffff7fe, 0x3ffffeffdffbffffe, 0x3ffffefffffbffffe, 0x3fffffffdfffffffe, 0x3fffffffffffffffe]
    0xd0d0d0d0d0d4343434343430c2d2d2d2d2d0c2d2d2d2d2d2c0d0d0d0d0d2c0d0d0d0d0d42420d0d0d0d0c0c2d2d2d2d (by decide +kernel)

private theorem order66 (A B : Finset (ZMod 66)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b66_0, b66_1, b66_2, b66_3, b66_4, b66_5, b66_6, b66_7,
    b66_8, b66_9, b66_10, b66_11, b66_12, b66_13, b66_14, b66_15] (by decide +kernel) A B

private def b67_0 : Batch 67 :=
  batch 67 [0x0, 0x7fffffffffffffffe]
    0x0 (by decide +kernel)

private theorem order67 (A B : Finset (ZMod 67)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b67_0] (by decide +kernel) A B

private def b68_0 : Batch 68 :=
  batch 68 [0x0, 0x400000000, 0x8000000020000, 0x8000400020000, 0x11111111111111110, 0x11111111511111110, 0x11119111111131110, 0x11119111511131110]
    0x808090908080909080809090808090944444409080808454444444408080808 (by decide +kernel)

private def b68_1 : Batch 68 :=
  batch 68 [0x44444444044444444, 0x44444444444444444, 0x4444c444044464444, 0x4444c444444464444, 0x55555555155555554, 0x55555555555555554, 0x5555d555155575554, 0x5555d555555575554]
    0x809090908454545080909090845454544444409080808090808080908080809 (by decide +kernel)

private def b68_2 : Batch 68 :=
  batch 68 [0xaaaa2aaaaaaa8aaaa, 0xaaaa2aaaeaaa8aaaa, 0xaaaaaaaaaaaaaaaaa, 0xaaaaaaaaeaaaaaaaa, 0xbbbb3bbbbbbb9bbba, 0xbbbb3bbbfbbb9bbba, 0xbbbbbbbbbbbbbbbba, 0xbbbbbbbbfbbbbbbba]
    0x809090908090909080909090845454544444409080808094444440908080809 (by decide +kernel)

private def b68_3 : Batch 68 :=
  batch 68 [0xeeee6eeeaeeeceeee, 0xeeee6eeeeeeeceeee, 0xeeeeeeeeaeeeeeeee, 0xeeeeeeeeeeeeeeeee, 0xffff7fffbfffdfffe, 0xffff7fffffffdfffe, 0xffffffffbfffffffe, 0xffffffffffffffffe]
    0x909090945454545440909090845454508080909080809090808090908080909 (by decide +kernel)

private theorem order68 (A B : Finset (ZMod 68)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b68_0, b68_1, b68_2, b68_3] (by decide +kernel) A B

private def b69_0 : Batch 69 :=
  batch 69 [0x0, 0x400000800000, 0x49249249249249248, 0x49249649249a49248, 0x1b6db69b6db65b6db6, 0x1b6db6db6db6db6db6, 0x1fffffbfffff7ffffe, 0x1ffffffffffffffffe]
    0x7072f2f06070607060706072e2e0606 (by decide +kernel)

private theorem order69 (A B : Finset (ZMod 69)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b69_0] (by decide +kernel) A B

private def b70_0 : Batch 70 :=
  batch 70 [0x0, 0x800000000, 0x100040010004000, 0x100040810004000, 0x1004010040100400, 0x1004010840100400, 0x1104050050104400, 0x1104050850104400]
    0x1414141415151414141415151414141415151414141415151c1c1c1c1c151c1c1c1c1c15464646464646141414141414 (by decide +kernel)

private def b70_1 : Batch 70 :=
  batch 70 [0x8002000000200080, 0x8002000800200080, 0x8102040010204080, 0x8102040810204080, 0x9006010040300480, 0x9006010840300480, 0x9106050050304480, 0x9106050850304480]
    0x1c1c1c1515151414141447471414141415151414141447471c1c1c15151514141414474714141414141d14141414141d (by decide +kernel)

private def b70_2 : Batch 70 :=
  batch 70 [0x20080200002008020, 0x20080200802008020, 0x2018024001200c020, 0x2018024081200c020, 0x21084210042108420, 0x21084210842108420, 0x2118425005210c420, 0x2118425085210c420]
    0x1414151515151414144747471414151515151414144747471c1c1c1c1c151c1c1c1c1c47141414141415141414141415 (by decide +kernel)

private def b70_3 : Batch 70 :=
  batch 70 [0x280822000022080a0, 0x280822008022080a0, 0x2818224001220c0a0, 0x2818224081220c0a0, 0x290862100423084a0, 0x290862108423084a0, 0x2918625005230c4a0, 0x2918625085230c4a0]
    0x1414151515151414144747471414151515151414144747471c1c1c151515141414144747141414141415141414141415 (by decide +kernel)

private def b70_4 : Batch 70 :=
  batch 70 [0x154451505505451154, 0x154451505d05451154, 0x154551545515455154, 0x154551545d15455154, 0x155455515545551554, 0x155455515d45551554, 0x155555555555555554, 0x155555555d55555554]
    0x1415151515151415151515151414141d1d1d1414141d1d1d141414141515141414141515141414141515141414141515 (by decide +kernel)

private def b70_5 : Batch 70 :=
  batch 70 [0x15c4535055056511d4, 0x15c453505d056511d4, 0x15c5535455156551d4, 0x15c553545d156551d4, 0x15d4575155457515d4, 0x15d457515d457515d4, 0x15d5575555557555d4, 0x15d557555d557555d4]
    0x1415151515151415151515151414141d1d1d1414141d1d1d1c1c1c151515141414141515141414141515141414141515 (by decide +kernel)

private def b70_6 : Batch 70 :=
  batch 70 [0x1744d1705507459174, 0x1744d1705d07459174, 0x1745d174551745d174, 0x1745d1745d1745d174, 0x1754d5715547559574, 0x1754d5715d47559574, 0x1755d575555755d574, 0x1755d5755d5755d574]
    0x1415151515151415151515151414151515151414141d1d1d141414141515141414141515141414141515141414141515 (by decide +kernel)

private def b70_7 : Batch 70 :=
  batch 70 [0x17c4d37055076591f4, 0x17c4d3705d076591f4, 0x17c5d374551765d1f4, 0x17c5d3745d1765d1f4, 0x17d4d77155477595f4, 0x17d4d7715d477595f4, 0x17d5d775555775d5f4, 0x17d5d7755d5775d5f4]
    0x1415151515151415151515151414151515151414151515151c1c1c1515151c1c1c151515141414141515141414141515 (by decide +kernel)

private def b70_8 : Batch 70 :=
  batch 70 [0x282a288aa2a88a2a0a, 0x282a288aaaa88a2a0a, 0x282b288ea2b88a6a0a, 0x282b288eaab88a6a0a, 0x283a2c8ba2e89a2e0a, 0x283a2c8baae89a2e0a, 0x283b2c8fa2f89a6e0a, 0x283b2c8faaf89a6e0a]
    0x1414151515151414151515151414141d1d1d1414141d1d1d141414141515141414141515141414141415141414141415 (by decide +kernel)

private def b70_9 : Batch 70 :=
  batch 70 [0x28aa2a8aa2a8aa2a8a, 0x28aa2a8aaaa8aa2a8a, 0x28ab2a8ea2b8aa6a8a, 0x28ab2a8eaab8aa6a8a, 0x28ba2e8ba2e8ba2e8a, 0x28ba2e8baae8ba2e8a, 0x28bb2e8fa2f8ba6e8a, 0x28bb2e8faaf8ba6e8a]
    0x1414151515151414151515151414151515151414151515151c1c1c151515141414141515141414141415141414141415 (by decide +kernel)

private def b70_10 : Batch 70 :=
  batch 70 [0x2a2aa8aaa2aa8aaa2a, 0x2a2aa8aaaaaa8aaa2a, 0x2a2ba8aea2ba8aea2a, 0x2a2ba8aeaaba8aea2a, 0x2a3aacaba2ea9aae2a, 0x2a3aacabaaea9aae2a, 0x2a3bacafa2fa9aee2a, 0x2a3bacafaafa9aee2a]
    0x1414151515151414151515151414151515151414141d1d1d1c1c1c1515151c1c1c151515141414141415141414141415 (by decide +kernel)

private def b70_11 : Batch 70 :=
  batch 70 [0x2aaaaaaaa2aaaaaaaa, 0x2aaaaaaaaaaaaaaaaa, 0x2aabaaaea2baaaeaaa, 0x2aabaaaeaabaaaeaaa, 0x2abaaeaba2eabaaeaa, 0x2abaaeabaaeabaaeaa, 0x2abbaeafa2fabaeeaa, 0x2abbaeafaafabaeeaa]
    0x1414151515151414151515151414151515151414151515151c1c1c1515151c1c1c151515141414141415141414141415 (by decide +kernel)

private def b70_12 : Batch 70 :=
  batch 70 [0x3d6e79daf7adcf3b5e, 0x3d6e79daffadcf3b5e, 0x3d6f79def7bdcf7b5e, 0x3d6f79deffbdcf7b5e, 0x3d7e7ddbf7eddf3f5e, 0x3d7e7ddbffeddf3f5e, 0x3d7f7ddff7fddf7f5e, 0x3d7f7ddffffddf7f5e]
    0x1415151515151415151515154646151515151414141d1d1d464646151515141414141515464646151515141414141515 (by decide +kernel)

private def b70_13 : Batch 70 :=
  batch 70 [0x3dee7bdaf7adef3bde, 0x3dee7bdaffadef3bde, 0x3def7bdef7bdef7bde, 0x3def7bdeffbdef7bde, 0x3dfe7fdbf7edff3fde, 0x3dfe7fdbffedff3fde, 0x3dff7fdff7fdff7fde, 0x3dff7fdffffdff7fde]
    0x141515151515141515151515461d1d1d1d1d141d1d1d1d1d464646151515141414141515464646151515141414141515 (by decide +kernel)

private def b70_14 : Batch 70 :=
  batch 70 [0x3f6ef9faf7afcfbb7e, 0x3f6ef9faffafcfbb7e, 0x3f6ff9fef7bfcffb7e, 0x3f6ff9feffbfcffb7e, 0x3f7efdfbf7efdfbf7e, 0x3f7efdfbffefdfbf7e, 0x3f7ffdfff7ffdfff7e, 0x3f7ffdffffffdfff7e]
    0x1c15151515151c15151515154646151515151414141d1d1d4646151515151414151515154646151515151414141d1d1d (by decide +kernel)

private def b70_15 : Batch 70 :=
  batch 70 [0x3feefbfaf7afefbbfe, 0x3feefbfaffafefbbfe, 0x3feffbfef7bfeffbfe, 0x3feffbfeffbfeffbfe, 0x3ffefffbf7efffbffe, 0x3ffefffbffefffbffe, 0x3ffffffff7fffffffe, 0x3ffffffffffffffffe]
    0x151515151515474747474747141d1d1d1d1d141d1d1d1d1d141415151515141415151515141415151515141415151515 (by decide +kernel)

private theorem order70 (A B : Finset (ZMod 70)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b70_0, b70_1, b70_2, b70_3, b70_4, b70_5, b70_6, b70_7,
    b70_8, b70_9, b70_10, b70_11, b70_12, b70_13, b70_14, b70_15] (by decide +kernel) A B

private def b71_0 : Batch 71 :=
  batch 71 [0x0, 0x7ffffffffffffffffe]
    0x0 (by decide +kernel)

private theorem order71 (A B : Finset (ZMod 71)) : ¬ IsVuza A B :=
  exclusion_of_batches [
    b71_0] (by decide +kernel) A B

/-- Every positive cyclic order strictly below 72 has a periodic factor in every nontrivial tiling. -/
theorem no_vuza_below_72 {n : ℕ} (hn : 0 < n) (hlt : n < 72) (A B : Finset (ZMod n)) : ¬ IsVuza A B := by
  interval_cases n <;> first
    | exact order1 A B
    | exact order2 A B
    | exact order3 A B
    | exact order4 A B
    | exact order5 A B
    | exact order6 A B
    | exact order7 A B
    | exact order8 A B
    | exact order9 A B
    | exact order10 A B
    | exact order11 A B
    | exact order12 A B
    | exact order13 A B
    | exact order14 A B
    | exact order15 A B
    | exact order16 A B
    | exact order17 A B
    | exact order18 A B
    | exact order19 A B
    | exact order20 A B
    | exact order21 A B
    | exact order22 A B
    | exact order23 A B
    | exact order24 A B
    | exact order25 A B
    | exact order26 A B
    | exact order27 A B
    | exact order28 A B
    | exact order29 A B
    | exact order30 A B
    | exact order31 A B
    | exact order32 A B
    | exact order33 A B
    | exact order34 A B
    | exact order35 A B
    | exact order36 A B
    | exact order37 A B
    | exact order38 A B
    | exact order39 A B
    | exact order40 A B
    | exact order41 A B
    | exact order42 A B
    | exact order43 A B
    | exact order44 A B
    | exact order45 A B
    | exact order46 A B
    | exact order47 A B
    | exact order48 A B
    | exact order49 A B
    | exact order50 A B
    | exact order51 A B
    | exact order52 A B
    | exact order53 A B
    | exact order54 A B
    | exact order55 A B
    | exact order56 A B
    | exact order57 A B
    | exact order58 A B
    | exact order59 A B
    | exact order60 A B
    | exact order61 A B
    | exact order62 A B
    | exact order63 A B
    | exact order64 A B
    | exact order65 A B
    | exact order66 A B
    | exact order67 A B
    | exact order68 A B
    | exact order69 A B
    | exact order70 A B
    | exact order71 A B

/-- The least positive order admitting a nontrivial aperiodic canon is exactly 72. -/
theorem least_vuza_order : IsLeast {n : ℕ | 0 < n ∧ ∃ A B : Finset (ZMod n), IsVuza A B} 72 := by
  refine ⟨⟨by decide, entry72, voice72, canon72⟩, ?_⟩
  rintro n ⟨hn, A, B, h⟩
  exact le_of_not_gt (fun hlt => no_vuza_below_72 hn hlt A B h)

end Musiclib.Math.Rhythm.Vuza
