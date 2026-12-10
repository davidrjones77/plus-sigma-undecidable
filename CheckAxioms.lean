import PlusSigmaH10

/-! Run `lake env lean CheckAxioms.lean`. Every line should print
`[propext, Classical.choice, Quot.sound]`. -/

-- 1. DPRM and Hilbert's tenth problem
#print axioms DPRM.dprm
#print axioms DPRM.hilbert_tenth_unsolvable

-- 2. Equations in `+` and `σ`
#print axioms PSH10.flat_undecidable
#print axioms PSH10.flat_pos_undecidable
#print axioms PSH10.plusSigma_undecidable
#print axioms PSH10.plusSigma_finiteness_undecidable
#print axioms PSH10.plusSigma_positive_undecidable
#print axioms PSH10.plusSigma_re
#print axioms PSH10.plusSigma_re_normal

-- The key lemmas
#print axioms PlusSigma.anchor
#print axioms PlusSigma.sq_iff
#print axioms PlusSigma.mul_iff
