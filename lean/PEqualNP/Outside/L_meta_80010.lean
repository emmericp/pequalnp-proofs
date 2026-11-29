import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80010 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29741942545 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [9, 17]⟩, ⟨.and, [10, 18]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
