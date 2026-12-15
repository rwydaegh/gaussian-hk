# Arithmetic certificate

Keep `check.py` and `data.txt` together. From this directory run

```sh
python3 -B check.py
```

Use Python 3.10 or later with assertions enabled. The script needs only the
standard library. It reads every decimal as an exact fraction. It reports a
Gaussian sum ceiling of 6.580770374163840351 and an achievable sum of
6.580770374163845272 nats per use. The difference is exactly 4921/10¹⁸.
A successful run ends with `All arithmetic checks passed.`

The paper gives the proof for all power allocations and the coding argument.
The script verifies the numerical inequalities.

* `gaussian_upper` checks the slopes, the two quadratics in increasing
  powers of x − 6482 and all five intercepts. The tangent points for E and R
  include the shift of 10⁻²⁷ in each coordinate.
* `schedule` checks the state fractions and powers. In `data.txt`, `l` is
  the first sender's power in R. The entries `u` and `v` are the private powers
  u_E and v_R in the paper. The fractions λ_E and λ_R are `z` and `y`. The three non-Gaussian coefficients in E
  are `a*m1`, `a` and `a*m2` for C₁, V₁ and C₂.
* `compare_layers` repeats the calculation with Gaussian inputs at the same
  powers, state fractions and decoding order. Each common rate is limited
  by the other receiver in both calculations. The program bounds the
  changes in the two common and two private decoding bounds. This comparison
  explains the example on page 2. The theorem compares the achievable pair
  with the full Gaussian region and uses a separate upper bound.
* `entropy` bounds the density ratios from below and computes the Gaussian
  moments through order eight. `achievable_sum` checks the six averaged
  information bounds, the idle fraction and both decoding margins.

For each positive integer, `logint` encloses repeated square roots on a
grid of spacing 2⁻²²⁰ until both endpoints lie in [1, 17/16]. The alternating
series for log(1 + x) gives a lower bound at order 40 and an upper bound at
order 41. The script undoes the square roots by doubling the log interval
at each step. For a fraction it subtracts the denominator's log interval
from the numerator's. All printed lower bounds round down.
