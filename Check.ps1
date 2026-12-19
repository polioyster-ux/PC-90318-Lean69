$ErrorActionPreference = 'Stop'
$lean = Join-Path $PSScriptRoot '..\..\work\lean-4.19.0-windows\bin\lean.exe'
if (!(Test-Path $lean)) { $lean = (Get-Command lean -ErrorAction Stop).Source }
$old = $env:LEAN_PATH
Push-Location $PSScriptRoot
try {
  $env:LEAN_PATH = $PSScriptRoot
  & $lean --version
  if ($LASTEXITCODE -ne 0) { throw 'Lean failed' }
  $modules = 'PC90318 GraphSteps CodeBound RankLower Blocks Small Five Width Average Projection Cut Missing Joint Four Six Squares Cube Family Closure Eight Obstruction Transport Local Marked Masks Pool FirstStar Fast Row Batch Catalogue Remaining Extras Lists Branch ShortTrees MidTrees Budget FinalTrees Completion Reflection Descent Relabel Orbit Frontier Routing Assignments OrbitCert00 OrbitCert01 OrbitCert02 OrbitCert03 OrbitCert04 OrbitCert05 OrbitCert06 OrbitCert07 OrbitCert08 OrbitCert09 OrbitCert10 OrbitCert11 Group00 Group01 Group02 Group03 Group04 Group05 Group06 Group07 Group08 Group09 Group10 Group11 Order63 Audit Rank77 Seven Rank85 DualCut Color Lift Rank93 Bounds TightFive Six67 Residual67 SixMasks MaskSound End67 Pivots Circuits ProductBound Joint67 Recut CellSize CellCount TwoCells LargeLayer LayerParity Rank67 Quotient67 Signature67 Independent67 SixTypes SixGroups SixPartition PackSix PackTest AllowedSix SixLoads Order69 Audit69'.Split(' ')
  foreach ($module in $modules) {
    Write-Output "Checking $module"
    & $lean -j 2 -s 65536 -o "$module.olean" "$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "$module failed" }
  }
} finally { Pop-Location; $env:LEAN_PATH = $old }
