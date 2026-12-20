import Holant.BinaryAlphabet
import Holant.BinaryPairCompletion

/-! A product of disjoint unary and binary factors on evenly many
positions has vanishing minors along a perfect matching. -/
set_option autoImplicit false
noncomputable section
namespace Holant.BinaryFactors
open Structure
open scoped Classical

private theorem factor_minor {D J : Type} {n k : ℕ}
    {p : Fin n → J} {g : J → Tensor D n}
    (hg : Local p g) (q : Fin n → Fin k)
    (refines : ∀ a b, p a = p b → q a = q b)
    (i : Fin k) (x y : Fin n → D) (j : J) :
    g j x * g j y = g j (mix (block q i) x y) * g j (mix (block q i) y x) := by
  by_cases hit : ∃ a, p a = j ∧ q a = i
  · obtain ⟨a,ha,hi⟩ := hit
    have side (u v : Fin n → D) : g j (mix (block q i) u v) = g j u := by
      refine hg j _ _ fun b hb => ?_
      have he : q b = i := (refines b a (hb.trans ha.symm)).trans hi
      simp [mix,he]
    rw [side,side]
  · have side (u v : Fin n → D) : g j (mix (block q i) u v) = g j v := by
      refine hg j _ _ fun b hb => ?_
      have he : q b ≠ i := fun e => hit ⟨b,hb,e⟩
      simp [mix,he]
    rw [side,side,mul_comm]

theorem Factored.pairing {D : Type} {n : ℕ} {f : Structure.Tensor D n}
    (h : Factored f) (he : Even n) : Structure.Pairing f := by
  obtain ⟨J,fin,p,g,hp,hg,hf⟩ := h
  obtain ⟨e,keep⟩ := hp.complete he
  let q : Fin n → Fin (n / 2) := fun a => (e a).1
  refine (pairing_iff_minors f).mpr ⟨he,q,block_size_of_equiv e,?_⟩
  intro i x y
  simp only [hf,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => factor_minor hg q keep i x y j

theorem factored_column {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {F : Alphabet D} (h : ∀ i, Factored (F.entry i)) :
    Structure.InColumn F .P := by
  rintro n ⟨_,he,G,_,bad⟩
  exact bad ((factored_diagram h G).pairing he)

end Holant.BinaryFactors
