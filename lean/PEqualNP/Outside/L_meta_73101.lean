import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73101 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658534 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
