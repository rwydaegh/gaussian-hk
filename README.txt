Gaussian Han–Kobayashi coding can be suboptimal on the two-sided Gaussian interference channel
Robin Wydaeghe, OpenAI Codex 6.3 Astra
Version 1

Open paper.pdf for the four-page proof. The file formal/Witness.lean states
the exact rate pair and gap in bits. The paper uses nats per channel use.

After extracting the ZIP, run these commands from the folder with this file.
Use a terminal on Linux, macOS or Windows with WSL. Install Git and Elan
(https://github.com/leanprover/elan) first. Elan installs Lean 4.36.0.
Lake downloads the dependencies pinned in formal/lake-manifest.json.
The first build needs internet access and several GB of free disk space.

    cd formal
    lake exe cache get
    LEAN_NUM_THREADS=2 lake build +Noiseberg:olean
    lake env lean Noiseberg.lean
    lake env lean Witness.lean

Both Lean commands should exit successfully. The final output lists the
axioms of concrete_counterexample and Noiseberg.disproof. For each theorem
expect only propext, Classical.choice and Quot.sound. See formal/README.md
for the source guide and attribution.

To check the arithmetic from the folder containing paper.pdf, run

    python3 -B certificate/check.py

Python 3.10 or later suffices. The last line should read
"All arithmetic checks passed." See certificate/README.md for details.

To check the extracted files, run sha256sum -c SHA256SUMS in the folder
with paper.pdf. On macOS use shasum -a 256 -c SHA256SUMS instead.
