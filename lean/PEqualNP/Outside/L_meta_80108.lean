import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80108 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12658111608 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [6, 20]⟩, ⟨.and, [7, 21]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [9, 19]⟩, ⟨.and, [10, 22]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩], 33⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
