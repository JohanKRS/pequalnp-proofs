import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58825

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58825

theorem PEqualNP.Outside.L_meta_58825 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114734 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58825.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58825.witness]
