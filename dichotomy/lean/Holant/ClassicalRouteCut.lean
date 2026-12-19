import Holant.ClassicalRouteWire
import Holant.ClassicalRouteOpenRows

/-! A visit at a selected pair of formal slots has the same wire
placement and matrix-sector labels as the next vertex. The tuple controls
of two visits can therefore be joined using the physical edge. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites

open Matrix Holant.Channel Holant.Cook.Directed Conditional Slot
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

namespace Profile

structure WireIndex {p q : Σ v, I v} (A : N.Profile p) (B : N.Profile q) where
  axis : A.L.I ≃ B.L.I
  label : A.J ≃ B.J
  transfer : ∀ i a, B.L.matrixSector (axis i) (label a) = (A.L.matrixSector i a)ᵀ

namespace WireIndex

abbrev point {p q : Σ v, I v} {A : N.Profile p} {B : N.Profile q} (P : WireIndex A B) :=
  P.label.prodCongr P.axis

def inverse {p q : Σ v, I v} {A : N.Profile p} {B : N.Profile q}
    (P : WireIndex A B) : WireIndex B A where
  axis := P.axis.symm
  label := P.label.symm
  transfer i a := by
    have h := congrArg Matrix.transpose (P.transfer (P.axis.symm i) (P.label.symm a))
    simpa only [Equiv.apply_symm_apply,Matrix.transpose_transpose] using h.symm

def forwards {t : N.Sources} {A : N.Profile t.val} {B : N.Profile (N.σ t.val)}
    (h : B = A.reverse (t := t)) (he : N.e t.val = Equiv.refl D) : WireIndex A B := by
  subst B
  refine ⟨Equiv.refl _,Equiv.refl _,fun i a => ?_⟩
  change (A.reverse (t := t)).L.matrixSector i a = _
  rw [reverse_matrixSector A (a,i),he]
  rfl

theorem forwards_point {t : N.Sources} {A : N.Profile t.val} {B : N.Profile (N.σ t.val)}
    (h : B = A.reverse (t := t)) (he : N.e t.val = Equiv.refl D) (a : A.Point) :
    (forwards h he).point a = Profile.flip t h a := by
  subst B
  rfl

theorem inverse_point {p q : Σ v, I v} {A : N.Profile p} {B : N.Profile q}
    (P : WireIndex A B) (a : A.Point) : P.inverse.point (P.point a) = a :=
  P.point.symm_apply_apply a

theorem point_cast {p q q' : Σ v, I v} {A : N.Profile p}
    (P : WireIndex A (W.item q)) (h : q = q') (a : A.Point) :
    (⟨q',(cast (congrArg (fun u => WireIndex A (W.item u)) h) P).point a⟩ : W.Point) =
      ⟨q,P.point a⟩ := by
  subst q'
  rfl

end WireIndex
end Profile

namespace Selection

open Assembly Change Route

private def wireIndexSide (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D)
    (s : N.Sources ⊕ N.Sources) :
    Profile.WireIndex (W.item (N.sides s)) (W.item (N.σ (N.sides s))) := by
  cases s with
  | inl s => exact Profile.WireIndex.forwards (W.dual s) (he s.val)
  | inr s => exact cast (congrArg (fun u => Profile.WireIndex (W.item (N.σ s.val)) (W.item u))
        (N.invol s.val).symm) (Profile.WireIndex.forwards (W.dual s) (he s.val)).inverse

def wireIndex (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D)
    (p : Σ v, I v) : Profile.WireIndex (W.item p) (W.item (N.σ p)) :=
  Equiv.piCongrLeft (fun p => Profile.WireIndex (W.item p) (W.item (N.σ p)))
    N.sides (W.wireIndexSide he) p

private theorem wireIndex_side (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D)
    (s : N.Sources ⊕ N.Sources) :
    W.wireIndex he (N.sides s) = W.wireIndexSide he s :=
  congrFun ((Equiv.piCongrLeft (fun p => Profile.WireIndex (W.item p) (W.item (N.σ p)))
    N.sides).symm_apply_apply (W.wireIndexSide he)) s

theorem wireIndex_source (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D)
    (s : N.Sources) :
    W.wireIndex he s.val = Profile.WireIndex.forwards (W.dual s) (he s.val) :=
  W.wireIndex_side he (.inl s)

theorem Wire.indices {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (g : W.Wire x y M) (he : ∀ p, N.e p = Equiv.refl D) :
    (⟨N.σ x.1,(W.wireIndex he x.1).point x.2⟩ : W.Point) = y := by
  cases g with
  | forward t a =>
    change (⟨N.σ t.val,(W.wireIndex he t.val).point a⟩ : W.Point) = _
    rw [W.wireIndex_source he t,Profile.WireIndex.forwards_point]
  | backward t a =>
    let P := Profile.WireIndex.forwards (W.dual t) (he t.val)
    have hflip : Profile.flip t (W.dual t) a = P.point a :=
      (Profile.WireIndex.forwards_point _ _ _).symm
    have hh := W.wireIndex_side he (.inr t)
    change W.wireIndex he (N.σ t.val) = _ at hh
    change (⟨N.σ (N.σ t.val),(W.wireIndex he (N.σ t.val)).point
      (Profile.flip t (W.dual t) a)⟩ : W.Point) = _
    rw [hflip,hh]
    change (⟨N.σ (N.σ t.val),
      (cast (congrArg (fun u => Profile.WireIndex (W.item (N.σ t.val)) (W.item u))
        (N.invol t.val).symm) P.inverse).point (P.point a)⟩ : W.Point) = ⟨t.val,a⟩
    exact (Profile.WireIndex.point_cast P.inverse (N.invol t.val).symm (P.point a)).trans
      (congrArg (Sigma.mk t.val) (P.inverse_point a))

variable [DecidableEq D] {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}

abbrev Formal (W : N.Selection) := Σ p, (W.item p).L.I

abbrev edgePlacement (x : W.Formal) := Physical.matrices (N.position x.1)
abbrev edgeSectors (x : W.Formal) := (W.item x.1).L.matrixSector x.2

def oppositeFormal (he : ∀ p, N.e p = Equiv.refl D) (x : W.Formal) : W.Formal :=
  ⟨N.σ x.1,(W.wireIndex he x.1).axis x.2⟩

omit [DecidableEq D] in
theorem edgeSectors_sectors (x : W.Formal) : Sectors (W.edgeSectors x) :=
  (W.item x.1).L.matrix_sectors x.2 (W.item x.1).panel.sectors

def visitRows (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ p, N.e p = Equiv.refl D) (v : V) (i j : W.Positions v) (hn : i ≠ j) :
    let x : W.Formal := ⟨⟨v,i.1⟩,i.2⟩
    let y := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    OpenRows S (W.edgePlacement x) (W.edgePlacement y) (W.edgeSectors x) (W.edgeSectors y) where
  labels := W.LabelsAt v
  space := Config (Local I (fun _ => D) v)
  control := arena (N.P v)
  sectors := family (W.E v)
  code := W.display_code v H
  maps := W.transition f v i j
  physical := W.visit_wire_gate H hf he v i j hn
  a a := a i.1
  b a := (W.wireIndex he ⟨v,j.1⟩).label (a j.1)
  transfer a hm := by
    have ha : W.ketAt f v a ≠ 0 :=
      fun hz => hm (W.transition_inactive i j a hn hz)
    obtain ⟨c,_,hc⟩ := hf.ready v
    obtain ⟨M,hM⟩ := W.transition_step i j a hf hn (hc a ha)
    refine ⟨M,(hc a ha).Bond i j,?_⟩
    change Step (W.firstSpace v i a)
      ((W.item (N.σ ⟨v,j.1⟩)).L.matrixSector
        ((W.wireIndex he ⟨v,j.1⟩).axis j.2)
        ((W.wireIndex he ⟨v,j.1⟩).label (a j.1))) M _ _
    rw [(W.wireIndex he ⟨v,j.1⟩).transfer]
    exact hM

theorem branch_at_label
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (v : V) (i : I v) (j : (W.item ⟨v,i⟩).J) :
    ∃ a : W.LabelsAt v, a i = j ∧ W.ketAt f v a ≠ 0 := by
  by_contra! hn
  let E := W.E v
  let A := Change.Bundle.one (Local I (fun _ => D) v) i
  let T : Matrix D D ℂ := E i j
  have h (u : I v) := (W.item ⟨v,u⟩).panel.sectors
  have cover := project_cover h (f := f v)
    (fun u => (W.item ⟨v,u⟩).panel.total.symm ▸ hs ⟨v,u⟩) i
  have hzero (a : W.LabelsAt v) : T * reduced (Conditional.project E (f v) a) A = 0 := by
    by_cases he : a i = j
    · have hz : Conditional.project E (f v) a = 0 := by
        rw [← Slot.Array.restore (W.grids v),show Slot.Array.localKet (W.grids v) (f v) a = 0
          from hn a he,Matrix.mulVec_zero]
      rw [hz,reduced,show unfoldAt 0 A (Change.Bundle.view _ _) rfl = 0 from rfl,
        Matrix.zero_mul,Matrix.mul_zero]
    have hp := project_inside h (f v) a i
    rw [← hp,← Matrix.mul_assoc]
    change (E i j * E i (a i)) * reduced (Conditional.project E (f v) a) A = 0
    rw [(h i).orth _ _ (Ne.symm he),Matrix.zero_mul]
  have eq := cover.span (1 - T) (fun a => by rw [sub_mul,Matrix.one_mul,hzero,sub_zero])
  rw [sub_mul,Matrix.one_mul,show T * (∑ j, E i j) = T from (h i).fix_sum j] at eq
  exact (h i).live j ((sub_eq_self.mp eq))

theorem visitRows_total (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (he : ∀ p, N.e p = Equiv.refl D) (v : V) (i j : W.Positions v) (hn : i ≠ j) :
    (W.visitRows H hf he v i j hn).Total := by
  let T := W.visitRows H hf he v i j hn
  have live (a : W.LabelsAt v) (ha : W.ketAt f v a ≠ 0) : T.maps a ≠ 0 := by
    obtain ⟨c,_,hc⟩ := hf.ready v
    obtain ⟨M,hM⟩ := W.transition_step i j a hf hn (hc a ha)
    exact map_live hM
  constructor
  · intro x
    obtain ⟨a,ha,hn⟩ := W.branch_at_label hs v i.1 x
    exact ⟨T.b a,T.maps a,a,ha,rfl,rfl,live a hn⟩
  · intro y
    obtain ⟨z,rfl⟩ := (W.wireIndex he ⟨v,j.1⟩).label.surjective y
    obtain ⟨a,ha,hn⟩ := W.branch_at_label hs v j.1 z
    exact ⟨T.a a,T.maps a,a,rfl,congrArg (W.wireIndex he ⟨v,j.1⟩).label ha,rfl,live a hn⟩

inductive Schedule (W : N.Selection) (he : ∀ p, N.e p = Equiv.refl D) :
    W.Formal → W.Formal → Type where
  | visit (v : V) (i j : W.Positions v) (h : i ≠ j) :
      Schedule W he ⟨⟨v,i.1⟩,i.2⟩ (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩)
  | append {x y z : W.Formal} : Schedule W he x y → Schedule W he y z → Schedule W he x z

namespace Schedule

variable {he : ∀ p, N.e p = Equiv.refl D} {x y : W.Formal}
  (s : Schedule W he x y) (H : Pauli.Physical S) (hf : W.Flat f)

def rows : OpenRows S (W.edgePlacement x) (W.edgePlacement y)
    (W.edgeSectors x) (W.edgeSectors y) := by
  induction s with
  | visit v i j h => exact W.visitRows H hf he v i j h
  | append a b A B => exact A.append B H (W.edgeSectors_sectors _)

theorem rows_total (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) :
    (s.rows H hf).Total := by
  induction s with
  | visit v i j h => exact W.visitRows_total H hf hs he v i j h
  | append a b ha hb =>
    exact (a.rows H hf).append_total (b.rows H hf) H (W.edgeSectors_sectors _) ha hb

theorem periodic (s : Schedule W he x x)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    {scale : ℕ} (h : 0 < scale) :
    Nonempty (Route.Periodic S (W.edgePlacement x) (W.edgeSectors x)
      (s.rows H hf).relation scale) := by
  have ht := s.rows_total H hf hs
  exact (s.rows H hf).close.periodic H (W.edgeSectors_sectors _) ht.1 ht.2 h

end Schedule

end Selection
end Holant.Pauli.Sites
