import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80536 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46636121104 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [19, 17]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [10, 18]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
