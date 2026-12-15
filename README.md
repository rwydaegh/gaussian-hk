# Gaussian Han–Kobayashi coding can be suboptimal on the two-sided Gaussian interference channel

[Paper (PDF)](paper.pdf)

[Zenodo preprint](https://doi.org/10.5281/zenodo.25236298) and [timestamp for version 1](https://robinwydaeghe.com/gaussian-hk/)

We give a channel where an achievable sum rate exceeds every Gaussian Han–Kobayashi sum rate by at least 4.921 × 10⁻¹⁵ nats per channel use, even with coded time sharing and power control.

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
