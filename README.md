# A counterexample to the conjectured optimality of Gaussian Han–Kobayashi coding

Robin Wydaeghe

[arXiv:2612.24778](https://arxiv.org/abs/2612.24778) | [Paper (PDF)](paper.pdf) | [Zenodo](https://doi.org/10.5281/zenodo.25236297) | [Version 1 and signed timestamp](https://robinwydaeghe.com/gaussian-hk/)

Gaussian Han–Kobayashi coding does not always achieve sum capacity on the two-sided Gaussian interference channel. We allow coded time sharing and power control.

## Check the proof

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
cd formal
lake exe cache get
LEAN_NUM_THREADS=2 lake build +Noiseberg:olean
lake env lean Noiseberg.lean
lake env lean Witness.lean
```

[Witness.lean](formal/Witness.lean) states the rate pair and the gap in bits. The paper uses nats. See the [proof guide](formal/README.md) for the expected output and source credits.

To check the numerical bounds separately, run `python3 -B certificate/check.py` from the repository root with Python 3.10 or later.
