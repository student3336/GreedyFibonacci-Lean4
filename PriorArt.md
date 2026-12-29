# Prior work and scope

Checked on 26 December 2026. This note describes a bounded search. It does not certify priority.

## Primary sources

1. Hoang Xuan Thanh, [OEIS A403651](https://oeis.org/A403651), contributed 14 December 2026. See also [text source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A403/A403651.seq), revision 29 dated 23 December 2026 in the retrieved copy. The comments record an asymptotic question and the exact count at the cutoff just below 12 times a power of two. The latter is marked conjectural, with numerical checks up to level 23.
2. Hoang Xuan Thanh, *Greedy sequences avoiding linear expressions – Book*, [v1](https://doi.org/10.5281/zenodo.25204338) and [v2.1](https://zenodo.org/records/25410610), §5.3, printed pages 63–65. The OEIS entry points to v1. Both versions were consulted. Section 5.3 gives a machine certificate and induction for Fibonacci deviations on a different family of levels, a count at cutoffs just below 100 times powers of two, and the error exponent. It also discusses the 37-state component and a spectral analysis. Those ideas and the exponent predate this project.
3. [OEIS b-file for A403651](https://oeis.org/A403651/b403651.txt). Used only to compare the first 10,000 selected terms to the independent direct generator. It is not imported by Lean or included in this archive.

## Search and comparison

Searches used the sequence ID, author and book title, the coefficient triple, Fibonacci and cutoff expressions, and combinations with Lean, proof, discrepancy and doubling. Indexed searches included GitHub, arXiv, MathOverflow, Left to Solve and TrureTuring. Public search indexing was sparse. The OEIS page, the OEIS data source, the table and both book versions were retrieved directly. A missing search result or an inaccessible page does not establish that no other proof exists.

No separate matching proof of the exact 12-based identity or the sharp power-of-two stride was located in the inspected material. Earlier machine work already supports the 100-based count and the asymptotic upper bound. The claimed contribution here is a short local derivation, a self-contained Lean verification and a uniform stride theorem. The proof does not identify the full transition spectrum or settle every question in the book.

## What Lean checks

The membership predicate is defined recursively from earlier positions. Greedy legality and the first-difference criterion are proved before the window recurrence. The proof uses the 32-state identity and induction, with no sequence data supplied as an axiom. The public declarations audited in verification.txt depend at most on the usual Lean axioms propext, Classical.choice and Quot.sound. No native_decide or admitted theorem is used.

The real growth-rate consequence is a written deduction from the integer bound. The project is AI-assisted and has not undergone external peer review. Suggested public description: “A Lean 4 proof for OEIS A403651 with a sharp dyadic discrepancy recurrence.”
