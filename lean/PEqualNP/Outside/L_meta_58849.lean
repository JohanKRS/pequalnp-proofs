import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58849

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58849

theorem PEqualNP.Outside.L_meta_58849 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147510 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58849.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58849.witness]
