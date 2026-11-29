import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80772 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6979224481 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 3]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
