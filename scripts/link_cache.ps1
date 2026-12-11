# Windows 下让当前检出的仓库复用已有的 Mathlib 包目录。
#
# 从仓库根运行；第二种写法用于指定现有包目录。
#   pwsh -File scripts/link_cache.ps1
#   pwsh -File scripts/link_cache.ps1 -Shared 'C:\Users\UynajGI\数学物理\.lake\packages'
#
# 已有链接会保留。脚本把空的本地包目录换成目录联接，遇到非空普通目录时会停下。

param(
    [string]$Shared = ''
)

$ErrorActionPreference = 'Stop'

$repo = Split-Path -Parent $PSScriptRoot
if (-not $Shared) {
    $Shared = Join-Path (Split-Path -Parent $repo) '.lake\packages'
}

if (-not (Test-Path -LiteralPath $Shared)) {
    throw "共享包目录不存在：$Shared"
}

$lake = Join-Path $repo '.lake'
$packages = Join-Path $lake 'packages'

if (-not (Test-Path -LiteralPath $lake)) {
    New-Item -ItemType Directory -Path $lake | Out-Null
}

if (Test-Path -LiteralPath $packages) {
    $item = Get-Item -LiteralPath $packages -Force
    if ($null -ne $item.LinkType) {
        Write-Host "已链接：$packages -> $($item.Target -join ', ')"
        exit 0
    }
    $entries = Get-ChildItem -LiteralPath $packages -Force
    if ($entries.Count -gt 0) {
        throw "$packages 已存在且非空、也不是链接；请先移走后重试。"
    }
    Remove-Item -LiteralPath $packages -Force
}

New-Item -ItemType Junction -Path $packages -Target $Shared | Out-Null
Write-Host "已创建：$packages -> $Shared"
