# 把 .lake/packages 链接到共享 Mathlib 缓存（仅 Windows）
#
# 用法：
#   pwsh -File scripts/link_cache.ps1
#   pwsh -File scripts/link_cache.ps1 -Shared 'C:\Users\UynajGI\数学物理\.lake\packages'
#
# 只创建 junction，不移动、不删除共享目录内容。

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
