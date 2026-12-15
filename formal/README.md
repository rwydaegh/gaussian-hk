# A finite counterexample to Gaussian Han–Kobayashi optimality

Start with [Witness.lean](Witness.lean). Its theorem `concrete_counterexample`
uses the definitions in [GaussianInterferenceChannel.lean](InfoTheory/Problems/GaussianInterferenceChannel.lean).
Both cross gains are √(1/2), the noise variances are one, and the power
limits are 512000 and 6400. The achievable pair is
(6.514584921748381626, 0.066185452415463646) in nats per channel use.
Its sum exceeds every sum in the closed Gaussian Han–Kobayashi region with
coded time sharing and power control by at least 4921 / 10¹⁸ nats per use.
The theorem divides these quantities by the natural logarithm of 2 to
express them in bits. All the displayed decimals are exact.

## Reproduce the check

Install Git and [Elan](https://github.com/leanprover/elan) and put the
Elan commands on your PATH. From the directory containing this file, run
the following commands in a POSIX shell. The first build needs internet
access to download Lean and the pinned dependencies.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=2 lake build +Noiseberg:olean
lake env lean Noiseberg.lean
lake env lean Witness.lean
```

On macOS, use `shasum -a 256 -c SHA256SUMS` for the first command.
The Mathlib cache speeds up the build. You can omit the cache command
to compile dependencies from source. Leave `lake-manifest.json` in place.
It pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes
the other package revisions. The toolchain is Lean 4.36.0.

Both Lean commands should exit successfully. The last one prints the axioms
of `concrete_counterexample` and `Noiseberg.disproof`. Each should list
only `propext`, `Classical.choice` and `Quot.sound`.

## Read the proof

* [Noiseberg.lean](Noiseberg.lean) proves `Noiseberg.operational` and
  `Noiseberg.disproof`. The latter negates
  `InfoTheory.Problems.GaussianInterferenceChannel.Statement` without hypotheses.
* [Gaussian.lean](Noiseberg/Gaussian.lean) proves the upper bound for
  the closure of the Gaussian region. [Rates.lean](Noiseberg/Rates.lean)
  gives the four layer rates.
* [States.lean](Noiseberg/States.lean) specifies the three phases.
  [Increments.lean](Noiseberg/Increments.lean) checks the mean score bounds.
  [Trials.lean](Noiseberg/Trials.lean) connects the input laws to the code
  construction.

The package includes the source of every local module used by the proof.
Some comments name earlier calculations or scripts that generated tables.
Lean checks the tables directly. No external scripts, input data, or
project checkout are required.

## Upstream sources

The 11 files under `InfoTheory/` are unmodified copies from the
`lean/InfoTheory/` directory of Gökhan Mergen,
[Agentic Information Theory: Lean 4 Open Problems, Proofs, and Preprints](https://github.com/gokhanmergen/agentic-information-theory/tree/3574810f12f95424cf1dbb12cecfdc0356bc66fa/lean/InfoTheory),
commit `3574810f12f95424cf1dbb12cecfdc0356bc66fa`.

Copyright 2026 the agentic-information-theory contributors.
For these files see the [Apache License 2.0](third-party/LICENSE),
[original notice](third-party/NOTICE) and
[upstream licensing notes](https://github.com/gokhanmergen/agentic-information-theory/blob/3574810f12f95424cf1dbb12cecfdc0356bc66fa/LICENSING.md).
The upstream notice describes the full repository. This package includes
only the problem statement and the core files it imports.
