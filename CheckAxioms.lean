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

-- 3. Single equations
#print axioms PSH10.single_undecidable
#print axioms PSH10.single_pos_undecidable
#print axioms PSH10.single_depth_two_undecidable
#print axioms PSH10.single_pos_depth_two_undecidable
#print axioms PSH10.single_of_system
#print axioms PSH10.flat_reduces_to_single
#print axioms PSH10.flat_pos_reduces_to_single_pos
#print axioms PSH10.single_param_undecidable
#print axioms PSH10.single_re

-- 4. Primes and squares; the number of divisors
#print axioms FlatLang.mulDef_of_primes_oddSq
#print axioms FlatLang.undecidable_of_mulDef
#print axioms FlatLang.primeSq_mulDef
#print axioms FlatLang.primeSq_undecidable
#print axioms FlatLang.tau_mulDef
#print axioms FlatLang.tau_undecidable
#print axioms FlatLang.primeSqInt_undecidable
#print axioms FlatLang.primeSqTerm_undecidable
#print axioms FlatLang.tauTerm_undecidable
#print axioms FlatLang.primeSqTermInt_undecidable
#print axioms FlatLang.totient_two_mul_le
#print axioms FlatLang.totient_two_mul_eq_iff

-- The key lemmas
#print axioms PlusSigma.anchor
#print axioms PlusSigma.sq_iff
#print axioms PlusSigma.mul_iff
#print axioms PlusSigma.P2L_eq_P2R_iff
#print axioms PlusSigma.eq_of_GadL_eq_GadR
