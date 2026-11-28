import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55378

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

end PEqualNP.Outside.L_meta_55378

theorem PEqualNP.Outside.L_meta_55378 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2346681 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55378.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_55378.witness]
