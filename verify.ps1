<#
  Build the formalization and check the axioms of every result.

    powershell -ExecutionPolicy Bypass -File .\verify.ps1 [-Jobs 2] [-MaxGB 12] [-SkipCache]

  1. lake exe cache get   (Mathlib build cache; skip with -SkipCache)
  2. lake build           (the MonsterCN library, at most -Jobs modules at a time; use -Jobs 1
                          with 16 GB of RAM)
  3. lake env lean VnatCN.lean (the final theorems), and check that every #print axioms reports only
     propext, Classical.choice and Quot.sound.
  Steps 2 and 3 run under a memory guard that stops any lean.exe started by this script once it
  uses more than -MaxGB GB. Logs are written to verify_logs\.
#>
param([int]$Jobs = 2, [double]$MaxGB = 12, [switch]$SkipCache)
$ErrorActionPreference = 'Continue'
$Root = $PSScriptRoot
Set-Location $Root
$Logs = Join-Path $Root 'verify_logs'
New-Item -ItemType Directory -Force -Path $Logs | Out-Null
$failed = $false

function Invoke-Guarded([string]$Name, [scriptblock]$Cmd) {
  $pre = @(Get-Process -Name lean -ErrorAction SilentlyContinue | ForEach-Object { $_.Id })
  $limit = [int64]($MaxGB * 1GB)
  $guard = Start-Job -ArgumentList $limit, (,$pre) -ScriptBlock {
    param([int64]$Limit, $Skip)
    while ($true) {
      foreach ($p in @(Get-Process -Name lean -ErrorAction SilentlyContinue)) {
        if ($Skip -contains $p.Id) { continue }
        $mem = [Math]::Max([int64]$p.WorkingSet64, [int64]$p.PrivateMemorySize64)
        if ($mem -gt $Limit) {
          'killed lean.exe PID {0} at {1:N1} GB' -f $p.Id, ($mem / 1GB)
          Stop-Process -Id $p.Id -Force -ErrorAction SilentlyContinue
        }
      }
      Start-Sleep -Seconds 2
    }
  }
  $log = Join-Path $Logs "$Name.log"
  try { & $Cmd 2>&1 | Tee-Object -FilePath $log | Out-Host; $code = $LASTEXITCODE }
  finally {
    $killed = @(Receive-Job $guard -ErrorAction SilentlyContinue)
    Stop-Job $guard; Remove-Job $guard -Force
    if (Test-Path $log) { $l = Get-Content $log; Set-Content -Path $log -Value $l -Encoding UTF8 }
  }
  if ($killed.Count -gt 0) { $killed | ForEach-Object { Write-Host $_ -ForegroundColor Red }; return 1 }
  return $code
}

if (-not $SkipCache) {
  Write-Host '=== lake exe cache get' -ForegroundColor Cyan
  & lake exe cache get
}

# Lake runs one lean process per hardware thread, which exhausts memory on the certificate files.
# Build in waves instead: modules grouped by import depth, at most -Jobs targets per lake call.
function Get-BuildBatches([int]$Size) {
  $deps = @{}
  $todo = New-Object System.Collections.Stack
  $todo.Push('MonsterCN')
  while ($todo.Count -gt 0) {
    $m = $todo.Pop()
    if ($deps.ContainsKey($m)) { continue }
    $file = Join-Path $Root (($m -replace '\.', '\') + '.lean')
    $d = @(Get-Content $file | Where-Object { $_ -match '^import\s+MonsterCN[.\w]*\s*$' } |
      ForEach-Object { ($_ -replace '^import\s+', '').Trim() })
    $deps[$m] = $d
    foreach ($x in $d) { $todo.Push($x) }
  }
  $depth = @{}
  foreach ($m in $deps.Keys) { $depth[$m] = 0 }
  do {
    $changed = $false
    foreach ($m in @($deps.Keys)) {
      foreach ($x in $deps[$m]) {
        if ($depth[$x] + 1 -gt $depth[$m]) { $depth[$m] = $depth[$x] + 1; $changed = $true }
      }
    }
  } while ($changed)
  $batches = @()
  foreach ($g in ($deps.Keys | Group-Object { $depth[$_] } | Sort-Object { [int]$_.Name })) {
    $ms = @($g.Group | Sort-Object)
    for ($i = 0; $i -lt $ms.Count; $i += $Size) {
      $batches += , @($ms[$i..([Math]::Min($i + $Size, $ms.Count) - 1)])
    }
  }
  return , $batches
}

Write-Host "=== lake build (at most $Jobs lean.exe at a time; memory guard: $MaxGB GB each)" -ForegroundColor Cyan
$batches = Get-BuildBatches $Jobs
$t = Measure-Command {
  $rc = Invoke-Guarded 'build' {
    $k = 0
    foreach ($b in $batches) {
      $k++
      Write-Output ('[{0}/{1}] {2}' -f $k, $batches.Count, ($b -join ' '))
      lake build @b --log-level=error -q
      if ($LASTEXITCODE -ne 0) { break }
    }
  }
}
Write-Host ('build time: {0:N1} min' -f $t.TotalMinutes)
if ($rc -ne 0) { Write-Host 'FAILED: lake build' -ForegroundColor Red; $failed = $true }

if (-not $failed) {
  Write-Host '=== lake env lean VnatCN.lean' -ForegroundColor Cyan
  $rc = Invoke-Guarded 'axioms' { lake env lean VnatCN.lean }
  $expected = @(Get-Content (Join-Path $Root 'VnatCN.lean') | Where-Object { $_ -match '^#print axioms ' }).Count
  $allowed = @('propext', 'Classical.choice', 'Quot.sound')
  $ok = 0; $bad = @()
  foreach ($line in Get-Content (Join-Path $Logs 'axioms.log')) {
    if ($line -match "^'.+' does not depend on any axioms$") { $ok++; continue }
    if ($line -match "^'.+' depends on axioms: \[(.*)\]$") {
      $ax = @($Matches[1] -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ })
      if (@($ax | Where-Object { $allowed -notcontains $_ }).Count -eq 0) { $ok++ } else { $bad += $line }
    } elseif ($line -match 'error') { $bad += $line }
  }
  Write-Host "results checked: $ok of $expected"
  if ($rc -ne 0 -or $bad.Count -gt 0 -or $ok -ne $expected) {
    $bad | ForEach-Object { Write-Host $_ -ForegroundColor Red }
    Write-Host 'FAILED: axiom check' -ForegroundColor Red; $failed = $true
  }
}

if ($failed) { Write-Host 'Verification FAILED.' -ForegroundColor Red; exit 1 }
Write-Host 'Verification passed: everything builds, and every result depends only on propext, Classical.choice and Quot.sound.' -ForegroundColor Green
exit 0
