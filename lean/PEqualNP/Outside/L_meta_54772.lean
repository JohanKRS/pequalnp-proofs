import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54772

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_54772

theorem PEqualNP.Outside.L_meta_54772 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274843687 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54772.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_54772.witness]
