import Holant.ResidueTerminalLabelled

/-! Map a sector evaluation into the ambient field. The enumeration
used by the input gauge and that used by the trace may differ. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Packed
open Matrix Physical
open scoped Classical

variable {C D W k J Ω : Type} [Field k] [Field J] [Field Ω] [Fintype C] [baseEq : DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype W] {I : W → Type}
  [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]

omit [(v : W) → Fintype (I v)] [(v : W) → DecidableEq (I v)] in
theorem sectorTrace_in_gauge (pin : (Σ v,I v) ≃ C × Bool)
    {q : C → Type} (M : ∀ c,q c → D → Prop) (v : ∀ c,q c)
    (φ : k →+* J) (θ : J →+* Ω) (ι : k →+* Ω)
    (comm : ∀ a,θ (φ a) = ι a) (P : C → Matrix D D J)
    (g : Physical.Group Ω C D) (f : Physical.Input k D I) (h : Physical.Input Ω D I)
    {de : DecidableEq C}
    (orbit : Packed.lift ι (Physical.pack pin f) =
      @Packed.act Ω C D _ _ de _ _ g (Physical.pack pin h))
    (mask : ∀ c,(g c).inv * ((P c).map θ) * (g c).val =
      Matrix.diagonal (fun i => if M c (v c) i then 1 else 0)) :
    θ (sectorTrace P (Physical.pack pin (fun u x => φ (f u x)))) =
      Many.Local.labelledSum pin q M v h := by
  have e : de = baseEq := Subsingleton.elim _ _
  subst de
  have eq : (fun x => θ (Physical.pack pin (fun u y => φ (f u y)) x)) =
      Packed.act g (Physical.pack pin h) := by
    refine Eq.trans ?_ orbit
    funext x
    change θ (∏ u, φ (f u (Physical.layout pin D x u))) = ι (∏ u, f u (Physical.layout pin D x u))
    rw [map_prod,map_prod]
    exact Finset.prod_congr rfl (fun u _ => comm _)
  rw [← sectorTrace_map θ,eq,sectorTrace_act]
  simp only [mask]
  exact sectorTrace_labelled pin M v h

end Holant.Channel.Filtration.Packed
