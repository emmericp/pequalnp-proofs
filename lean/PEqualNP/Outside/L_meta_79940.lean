import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79940 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50060102187 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 17]⟩, ⟨.and, [8, 18]⟩, ⟨.and, [9, 19]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
