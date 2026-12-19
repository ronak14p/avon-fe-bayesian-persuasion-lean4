# The price of a receiver guarantee in Bayesian persuasion

Open **main.pdf** for the 11-page paper. Sections 9 and 10 give the granular assumption record. The manuscript is anonymous and independent of the Formal Economics project.

## Result

For a binary prior p below an approval threshold k, let t be the break-even probability, l the lowest independent delivery probability, r the promised receiver surplus and c the fee for running the test. The largest feasible floor is l(1−t)p. In the feasible range the largest worst-case net sender payoff is

    l min(p/k, (p−r/l)/t) − c.

The paper specifies approval at equality, visible erasures, a fixed fee even upon erasure and no option to opt out after accepting the contract. A strict receiver loss relative to silence requires a discrepancy between the decision and welfare cutoffs in this model. Calibrated sender optima preserve receiver surplus. The higher-level modeling choice of independent erasure is encoded directly in the objective and floor.

## Proof map

* Split.lean proves implementation including null events and constructive support reduction.
* Envelope.lean proves compact attainment, minimal concave majorization, the finite-menu theorem and a matching lower bound for pure menus. The result on a discrete menu uses its convex hull. Beliefs outside that menu are unavailable. The compact extension assumes continuous coordinates.
* Threshold.lean treats every binary posterior directly, including the discontinuity, and derives the commitment benchmark and exact joint region.
* Persuasion.lean proves the welfare, skepticism, loss and robust frontier formulas. The direct frontier statement is over two messages. The universal bounds in bounds, ceiling and robustUpper apply to every finite plan.
* Audit.lean and Statements.lean generate axioms.txt and statements.txt for all 36 theorems. The three standard dependencies are propext, Classical.choice and Quot.sound.

## Reproduction

Run from this directory with a populated package cache and the Tectonic bundle available.

    source ./env.sh
    lake build
    lake env lean Audit.lean
    python3 verify.py
    ./build.sh

The standalone checker needs only Python 3 with fractions.Fraction and writes three TikZ inputs. Run without optimization. It solves menu programs by basis enumeration and robust programs by independent enumeration of joint-table vertices. Plot coordinates alone are rounded. The source and verification.txt report the grids and case counts.

The complete build also checks every axiom list, assumption row, PDF page count, typesetting log, identifying strings and checksum. The tested environment uses Lean 4.33.1, the pinned Mathlib release, Python 3.14.8, Tectonic 0.17.0, Poppler, GNU coreutils and strings. The local Lake package cache is shared. For a fresh environment have Lake provision the locked dependencies and obtain the Mathlib binary cache with lake exe cache get. Prime the TeX bundle with tectonic main.tex before offline rebuilding. PDF byte equality is tested on the stated toolchain and cached fonts.

SHA256SUMS.txt covers every distributed file except itself. The disposable .lake dependency and build cache is outside the artifact set. No project source lives there.
