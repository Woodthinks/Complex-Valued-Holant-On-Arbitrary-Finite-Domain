import Holant.MachineFibrePhysicalAnswer
import Holant.PackedFibreExtraction

/-! Split a physical joint coordinate into the exact registered and pure
slots named by the compact solver graph. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book Oracle.Tour Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D : Type} {d : Data D} {a : ℕ} (G : PhysicalLayout d a)

abbrev regOwner (i : Fin G.regBook.entries.length) := (G.registeredPlace i).1
abbrev pureOwner (i : Fin G.pureBook.entries.length) := (G.purePlace i).1

abbrev ActiveOn (e : d.C) :=
  {i : Fin (d.formalSize a) // (G.retained i ∨ G.pure i) ∧ (formalPlace d i).1 = e}

abbrev SlotWord (e : d.C) := ∀ i : G.ActiveOn e,Fin (G.degree i.val)

private def slots (e : d.C) :
    ({i // G.regOwner i = e} ⊕ {i // G.pureOwner i = e}) ≃ G.ActiveOn e :=
  Equiv.ofBijective (fun j => match j with
    | .inl r => ⟨(G.regBook.order.symm r.val).val,.inl (G.regBook.order.symm r.val).property,r.property⟩
    | .inr p => ⟨(G.pureBook.order.symm p.val).val,.inr (G.pureBook.order.symm p.val).property,p.property⟩) (by
  constructor
  · intro s t eq
    cases s with
    | inl r =>
      cases t with
      | inl u =>
        exact congrArg Sum.inl (Subtype.ext (G.regBook.order.symm.injective
          (Subtype.ext (congrArg (fun z : G.ActiveOn e => z.val) eq))))
      | inr u =>
        have eq' : (G.regBook.order.symm r.val).val = (G.pureBook.order.symm u.val).val := congrArg Subtype.val eq
        exact (G.disjoint _ (G.regBook.order.symm r.val).property
          (eq'.symm ▸ (G.pureBook.order.symm u.val).property)).elim
    | inr p =>
      cases t with
      | inl u =>
        have eq' : (G.pureBook.order.symm p.val).val = (G.regBook.order.symm u.val).val := congrArg Subtype.val eq
        exact (G.disjoint _ (G.regBook.order.symm u.val).property
          (eq' ▸ (G.pureBook.order.symm p.val).property)).elim
      | inr u =>
        exact congrArg Sum.inr (Subtype.ext (G.pureBook.order.symm.injective
          (Subtype.ext (congrArg (fun z : G.ActiveOn e => z.val) eq))))
  · intro i
    rcases i.property.1 with reg|pure
    · let key := G.regBook.order ⟨i.val,reg⟩
      have atWire : G.regOwner key = e := by simpa [key,regOwner,registeredPlace] using i.property.2
      exact ⟨.inl ⟨key,atWire⟩,Subtype.ext (by simp [key])⟩
    · let key := G.pureBook.order ⟨i.val,pure⟩
      have atWire : G.pureOwner key = e := by simpa [key,pureOwner,purePlace] using i.property.2
      exact ⟨.inr ⟨key,atWire⟩,Subtype.ext (by simp [key])⟩)

def slotSplit (e : d.C) : G.SlotWord e ≃
    (∀ i : {i // G.regOwner i = e},Fin (G.regDegree i.val)) ×
    (∀ i : {i // G.pureOwner i = e},Fin (G.pureDegree i.val)) :=
  (Equiv.piCongrLeft' (fun i : G.ActiveOn e => Fin (G.degree i.val)) (G.slots e).symm).trans
    (Equiv.sumPiEquivProdPi _)

private def localPort (s : FormalEnd d a) {v : d.W} (h : d.formalOwner s = v) : d.I v :=
  cast (congrArg d.I h) (d.formalIncidence s).2

private theorem localPort_sigma (s : FormalEnd d a) {v : d.W} (h : d.formalOwner s = v) :
    (⟨v,localPort s h⟩ : Σ v,d.I v) = d.formalIncidence s := by
  unfold formalOwner at h
  cases h
  exact Sigma.eta _

private theorem localPort_end (s : FormalEnd d a) {v : d.W} (h : d.formalOwner s = v) :
    d.pin ⟨v,localPort s h⟩ = (d.formalWire s,s.2) := by
  rw [localPort_sigma s h]
  exact d.pin.apply_symm_apply _

variable {labels : Fin G.regBook.entries.length → Type} [∀ i,Fintype (labels i)]
  (packet : ∀ i,labels i → Relay.Label (Fin (G.regDegree i)) d.K)
  {A : d.C → Type} (word : ∀ e,A e ≃ G.SlotWord e)

def sectorWiring : Fibre.SectorWiring (G.skeleton d.K labels packet) A where
  vertex := d.nodes.order.symm
  regOwner := G.regOwner
  pureOwner := G.pureOwner
  split e := (word e).trans (G.slotSplit e)
  regPort v j := localPort (G.regTip v j).val (G.regTip v j).property.2
  purePort v j b := localPort (G.pairEnd v j b) (G.pairEnd_site v j b)
  reg_at v j := by
    change (G.registeredPlace (G.regAddress v j).1).1 =
      (d.pin ⟨vertex v,localPort (G.regTip v j).val (G.regTip v j).property.2⟩).1
    rw [localPort_end]
    simp only [registeredPlace,regAddress,Equiv.symm_apply_apply]
    rfl
  pure_at v j b := by
    change (G.purePlace (G.pureAddress v j b).1).1 =
      (d.pin ⟨vertex v,localPort (G.pairEnd v j b) (G.pairEnd_site v j b)⟩).1
    rw [localPort_end]
    simp only [purePlace,pureAddress,Equiv.symm_apply_apply]
    rfl

theorem sectorWiring_oriented : (G.sectorWiring packet word).Oriented where
  reg v j := by
    change (G.regTip v j).val.2 = (d.pin ⟨vertex v,
      localPort (G.regTip v j).val (G.regTip v j).property.2⟩).2
    rw [localPort_end]
  pure v j b := by
    change (G.pairEnd v j b).2 = (d.pin ⟨vertex v,localPort (G.pairEnd v j b) (G.pairEnd_site v j b)⟩).2
    rw [localPort_end]



/-- Discard exactly the dimension-one placeholders of the numerical
joint frame and keep the live coordinates in the solver's wire order. -/
def shapedSlots (e : d.C) (s : Fin a → ℕ)
    (active : ∀ i, G.retained i ∨ G.pure i ↔ 0 < G.degree i)
    (size : ∀ i, (formalPlace d i).1 = e → s (formalPlace d i).2 = G.degree i) :
    (∀ j, Fin (max 1 (s j))) ≃ G.SlotWord e := by
  let key (i : G.ActiveOn e) := (formalPlace d i.val).2
  have injective : Function.Injective key := by
    intro i j eq
    exact Subtype.ext ((formalPlaceEquiv d a).injective
      (Prod.ext (i.property.2.trans j.property.2.symm) eq))
  have lookup (j : Fin a) (hj : 0 < s j) : ∃ i : G.ActiveOn e,key i = j := by
    let i := (formalPlaceEquiv d a).symm (e,j)
    have eq : formalPlace d i = (e,j) := (formalPlaceEquiv d a).apply_symm_apply _
    have eh : (formalPlace d i).1 = e := congrArg Prod.fst eq
    have ej : (formalPlace d i).2 = j := congrArg Prod.snd eq
    have hk := size i eh
    rw [ej] at hk
    exact ⟨⟨i,(active i).mpr (hj.trans_eq hk),eh⟩,ej⟩
  let u (i : G.ActiveOn e) : Fin (max 1 (s (key i))) ≃ Fin (G.degree i.val) :=
    finCongr ((congrArg (max 1) (size i.val i.property.2)).trans
      (max_eq_right ((active i.val).mp i.property.1)))
  refine Equiv.ofBijective (fun x i => u i (x (key i))) ⟨?_,?_⟩
  · intro x y eq
    funext j
    by_cases pos : 0 < s j
    · obtain ⟨i,rfl⟩ := lookup j pos
      exact (u i).injective (congrFun eq i)
    · apply Fin.ext
      have hx := (x j).isLt
      have hy := (y j).isLt
      omega
  · intro y
    let x : ∀ j, Fin (max 1 (s j)) := fun j =>
      if h : 0 < s j then
        let i := (lookup j h).choose
        Fin.cast (congrArg (fun t => max 1 (s t)) (lookup j h).choose_spec) ((u i).symm (y i))
      else ⟨0,by omega⟩
    refine ⟨x,?_⟩
    funext i
    apply (u i).eq_symm_apply.mp
    have pos : 0 < s (key i) :=
      ((active i.val).mp i.property.1).trans_eq (size _ i.property.2).symm
    have eq := injective (lookup (key i) pos).choose_spec
    apply Fin.ext
    simp only [x,dite_eq_left pos,Fin.val_cast]
    exact congrArg (fun t => ((u t).symm (y t)).val) eq

open ClassicalSum.Cycle

variable (coeff : ∀ v, (∀ i : d.I v, A (Physical.edge d.pin v i)) → d.K)

def jointFibre : Fibre d.K :=
  (G.sectorWiring packet word).extract (G.sectorWiring_oriented packet word) coeff

/-- The terminal table has one solver key per local input. Its registered
slice and all pure matrices use the very same marks, including when one
of the two classes of slots is empty. -/
theorem joint_walk [∀ e, Fintype (A e)] {Ω : Type} [Field Ω] [Algebra d.K Ω]
    {q m : ℕ} (cert : (G.jointFibre packet word coeff).Valid q m Ω) :
    let B := G.jointFibre packet word coeff
    ∃ z : B.Marks, B.valid z ∧ (B.load z).Certified q m Ω ∧
      (∑ x : ∀ e,A e, ∏ v,coeff v (fun i => x (Physical.edge d.pin v i))) =
        (B.load z).value * Walk.product (B.circle.walks (B.matrices z) q) := by
  choose z hz using cert.active
  exact ⟨z,hz,cert.tests z hz,
    ((G.sectorWiring packet word).extract_value (G.sectorWiring_oriented packet word) coeff).trans
      (Fibre.walk_result cert.product hz cert.small)⟩


namespace HeadPacketReads
variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
    {e : Oracle.Index (fun x => (S x).K)} {Gx : ∀ x,PhysicalLayout (S x) a} {w m : ℕ}
    (P : HeadPacketReads enc e Gx w)
    {T : ∀ x,(S x).C → Type}
    (coord : ∀ x i, T x i ≃ (Gx x).SlotWord i)
    (F : ∀ x v,(∀ i : (S x).I v,T x (Physical.edge (S x).pin v i)) → (S x).K)

/-- Translate a full solver query by one inverse permutation of the terminal
slots, without separately choosing a fresh basis for either type of slot. -/
def jointEntries : P.Coefficients := fun x i z =>
  let W := (Gx x).sectorWiring (P.line x) (coord x)
  let o := (Gx x).sectorWiring_oriented (P.line x) (coord x)
  F x (W.vertex i) ((W.coordinates o i).symm z)

variable [∀ x i,Fintype (T x i)]
    {Ω : X → Type} [∀ x,Field (Ω x)] [∀ x,Algebra (S x).K (Ω x)]
    [∀ x,IsAlgClosed (Ω x)] {p : X → ℕ}
    [∀ x,Fact (p x).Prime] [∀ x,CharP (S x).K (p x)]

theorem joint_answer (h : Reads enc Gx) (ops : e.RingOps false (fun _ => True) enc)
    (read : P.ReadCoefficients (P.jointEntries coord F))
    (cert : ∀ x,((Gx x).jointFibre (P.line x) (coord x) (F x)).Valid w m (Ω x))
    (hp : ∀ x,w < p x) :
    e.Item false (fun _ => True) enc (fun x =>
      ∑ y : ∀ j,T x j, ∏ v,F x v (fun i => y (Physical.edge (S x).pin v i))) := by
  apply (P.answer (P.jointEntries coord F) h ops read cert hp).cong
  intro x
  exact ((Gx x).sectorWiring (P.line x) (coord x)).extract_value
    ((Gx x).sectorWiring_oriented (P.line x) (coord x)) (F x) |>.symm

end HeadPacketReads

end Holant.Channel.Filtration.Data.PhysicalLayout
