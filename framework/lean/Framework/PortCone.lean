import Framework.Realizes
import Holant.Regular

/-! Closedness of pairing and persistence of the active-boundary
cone under partial contractions, including repeated use of one tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace Holant.Framework.Ports
open Holant.Interpolation
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D] [DecidableEq D]
variable {F : Alphabet D} {s t : Finset A} {f g : Table A D}

omit [Fintype D] [DecidableEq D] in
/-- One separating polynomial for a failed pairing, obtained by choosing
a failing minor for each short candidate at a single site. -/
theorem obstruction (bad : ¬ Small f s) :
    ∃ P : Table A D → ℂ, Regular P ∧ P f ≠ 0 ∧ ∀ g, Small g s → ∀ c : ℂ, P (c • g) = 0 := by
  classical
  unfold Small at bad
  push Not at bad
  obtain ⟨i,hi,h⟩ := bad
  let U := {t : Finset A // t ⊆ s ∧ i ∈ t ∧ t.card ≤ 2}
  have no (u : U) : ¬ Sep f u.val := h _ u.property.1 u.property.2.1 u.property.2.2
  unfold Sep at no
  push Not at no
  choose x y e using no
  let minor (g : Table A D) (u : U) :=
    g (x u)*g (y u) - g (paste u.val (x u) (y u))*g (paste u.val (y u) (x u))
  refine ⟨fun g => ∏ u, minor g u,Regular.prod (fun u =>
    ((Regular.var _).mul (Regular.var _)).sub ((Regular.var _).mul (Regular.var _))),
    Finset.prod_ne_zero_iff.mpr (fun u _ => sub_ne_zero.mpr (e u)),?_⟩
  intro g hg c
  obtain ⟨t,le,m,k,cut⟩ := hg i hi
  let u : U := ⟨t,le,m,k⟩
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  exact sub_eq_zero.mpr (cut.scale (c := c) _ _)

def InCone (F : Alphabet D) (s : Finset A) (f : Table A D) : Prop :=
  f ∈ cone (Set.range (val (F := F) (s := s)))

theorem InCone.witness (h : InCone F s f) (a : 4 ≤ s.card) (ev : Even s.card)
    (bad : ¬ Small f s) : Structure.Witness F s.card := by
  obtain ⟨P,r,z,k⟩ := obstruction bad
  obtain ⟨_,⟨c,_,⟨G,rfl⟩,rfl⟩,ne⟩ := hull_witness r h z
  have no : ¬ Small (val G) s := fun e => ne (k _ e c)
  have g : Realizes F s (val G) G.vertices :=
    ⟨G,rfl,1,one_ne_zero,fun x => (one_mul _).symm⟩
  obtain ⟨H,_,u,v⟩ := g.witness ev no
  exact ⟨a,ev,H,u,v⟩

theorem InCone.start (h : f ∈ cone (Set.range (Diagram.eval (F := F) (B := A)))) :
    InCone F Finset.univ f := by
  let q : (↥(Finset.univ : Finset A)) ≃ A := Equiv.subtypeUnivEquiv Finset.mem_univ
  refine cone_mono ?_ h
  rintro _ ⟨G,rfl⟩
  refine subset_cone _ ⟨Glue.rename G q.symm,?_⟩
  funext x
  rw [val,Glue.eval_rename]
  rfl

theorem InCone.mirror (h : InCone F (both s) (marginal f s)) :
    InCone F (both s) (starTable (marginal f s)) := by
  have eq : starTable (marginal f s) = marginal f s ∘ flip := funext (hermitian f s)
  rw [eq]
  refine cone_substitution (f := fun g => g ∘ flip) (fun x => Regular.var _)
    (fun _ _ c => ⟨c,rfl⟩) ?_ h
  rintro _ ⟨G,rfl⟩
  refine subset_cone _ ⟨Glue.rename G (swap s),?_⟩
  funext x
  rw [val,Glue.eval_rename]
  rfl

def parallel (t : Finset A) (f g : Table A D) : Table (A × Bool) D :=
  fun x => ∑ z : A → D, f (paste t (side x false) z) * g (paste t (side x true) z)

theorem InCone.parallel (h : InCone F s f) (k : InCone F s g) (le : t ⊆ s) :
    InCone F (both t) (Ports.parallel t f g) := by
  refine cone_substitution (f := fun a => Ports.parallel t a g)
    (fun x => Regular.sum (fun i => (Regular.var _).mul (Regular.const _))) ?_ ?_ h
  · intro a _ c
    exact ⟨c,funext fun x => by simp only [Ports.parallel,Pi.smul_apply,smul_eq_mul,
      mul_assoc,Finset.mul_sum]⟩
  rintro _ ⟨G,rfl⟩
  refine cone_substitution (f := Ports.parallel t (val G))
    (fun x => Regular.sum (fun i => (Regular.const _).mul (Regular.var _))) ?_ ?_ k
  · intro a _ c
    exact ⟨c,funext fun x => by simp only [Ports.parallel,Pi.smul_apply,smul_eq_mul,
      mul_left_comm _ c,Finset.mul_sum]⟩
  rintro _ ⟨H,rfl⟩
  have e : Ports.parallel t (val G) (val H) = copies (s \ t) D • val (contract le G H) :=
    funext fun x => (contract_eval le G H x).symm
  rw [e]
  exact cone_smul (subset_cone _ (Set.mem_range_self _)) _

theorem InCone.reduce (h : InCone F s f) (g : InCone F s (starTable f)) (le : t ⊆ s) :
    InCone F (both t) (marginal f t) := by
  have e : marginal f t = Ports.parallel t f (starTable f) := by
    funext x
    simp only [marginal,red,Ports.parallel,starTable]
  rw [e]
  exact h.parallel g le

end Holant.Framework.Ports
