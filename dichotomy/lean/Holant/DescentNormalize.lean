import Holant.DescentInduction
import Holant.DescentModel

/-! Feeding the actual integral vertex tables into the descent induction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Channel.Filtration Descent
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    {T : Integral.Model F} {G : Instance F} {k : Type} [Field k] [Finite k]
    {ρ : AdjoinRoot T.poly →+* k} {t : Physical.Input k D (ports G)}

def Normalizes (normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop)
    (t : Physical.Input k D (ports G)) (p : ℕ) :=
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (j : k →+* L) (g : Physical.Input L D (ports G)),
    normal L g ∧ Packed.Orbit (Packed.lift j (Physical.pack (Many.ends G) t))
      (Physical.pack (Many.ends G) g)

set_option maxHeartbeats 600000 in
theorem Reduced.normalize (h : Reduced T ρ G t) (hn : Physical.pack (Many.ends G) t ≠ 0)
    (hv : 0 < G.vertices) {p : ℕ} [CharP k p] (hp : p.Prime)
    (normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop)
    (hc : ∀ {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
      (j : k →+* L) (v : Place L) (b : AdjoinRoot T.poly →+* v.A),
      v.A.subtype.comp b = Integral.specialize T.α → v.reduce.comp b = j.comp ρ →
      ∃ family : Physical.Input v.A D (ports G) → Prop,
        family (fun u r => b (T.table (G.graph.label u) r)) ∧
        ∀ X, family X → Fibre v (bundle v (Many.ends G) X)
          (Packed.lift j (Physical.pack (Many.ends G) t)) →
          Nonempty (Descent.Chart v p (Many.ends G) family (normal L) X)) :
    Normalizes normal t p := by
  have : Nonempty (Fin G.vertices) := ⟨⟨0,hv⟩⟩
  obtain ⟨L,l,m,c,j,v,b,hι,hφ,hX,_,_⟩ := h.model hn p
  obtain ⟨family,hy,hz⟩ := hc j v b hι hφ
  exact ⟨L,l,m,c,j,descend hp hz _ hy hX⟩

end Holant.Oracle.Modular
