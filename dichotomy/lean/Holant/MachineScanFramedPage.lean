import Holant.MachineScanPageReplay
import Holant.ChannelFlagSpinReplay
import Holant.MachineScanSpinDecisions

/-! Track the complex playback chart separately from the change into
the computing coordinates. Only matrices in the playback chart need
integral lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent Channel.Filtration Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X Y K Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Field K] [Field Ω]

structure ChartFrame (X Y Ω : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Field Ω] where
  source : View ℂ X
  numeric : BasisMap X Y Ω

namespace ChartFrame
variable (a : ChartFrame X Y Ω) {π : Place Ω} {ρ : K →+* Ω}

def dual : ChartFrame X Y Ω := ⟨a.source.dual,a.numeric.dual⟩

theorem dual_dual : a.dual.dual = a := by
  cases a
  simp only [dual,View.twice]
  rfl

def Holds (π : Place Ω) (ρ : K →+* Ω) (M : Channel.Op (X × X))
    (N : Matrix (Y × Y) (Y × Y) K) : Prop :=
  (a.numeric.pair a.numeric).Holds π ρ (Controlled.conj (a.source.pair a.source).g M) N

variable {a} {M M' : Channel.Op (X × X)} {N N' : Matrix (Y × Y) (Y × Y) K}

theorem Holds.mul (h : a.Holds π ρ M N) (g : a.Holds π ρ M' N') :
    a.Holds π ρ (M * M') (N * N') := by
  unfold Holds at *
  rw [Controlled.conj_mul]
  exact h.mul g

theorem Holds.transpose (h : a.Holds π ρ M N) : a.dual.Holds π ρ Mᵀ Nᵀ := by
  unfold Holds at *
  change (a.numeric.dual.pair a.numeric.dual).Holds π ρ
    (Controlled.conj (a.source.dual.pair a.source.dual).g Mᵀ) Nᵀ
  rw [← BasisMap.pair_dual,← View.dual_pair,View.adjoint]
  exact h.transpose

theorem Holds.whole (h : a.Holds π ρ M N) :
    a.Holds π ρ (Slot.flipGate (Equiv.prodComm X X) * M)
      (N.submatrix (Equiv.prodComm Y Y) id) := by
  have fixed : Controlled.conj (a.source.pair a.source).g (Slot.flipGate (Equiv.prodComm X X)) =
      Slot.flipGate (Equiv.prodComm X X) := by
    unfold Controlled.conj
    change (a.source.g.val ⊗ₖ a.source.g.val) * Slot.flipGate (Equiv.prodComm X X) *
      (a.source.pair a.source).g.inv = _
    rw [← Slot.commute,Matrix.mul_assoc]
    change Slot.flipGate (Equiv.prodComm X X) *
      ((a.source.pair a.source).g.val * (a.source.pair a.source).g.inv) = _
    rw [Units.val_inv,Matrix.mul_one]
  unfold Holds at *
  rw [Controlled.conj_mul,fixed]
  exact h.whole

end ChartFrame
end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart.Transfer Channel.Filtration.ReplayOp Descent
open Slot Conditional Replay Slot.Array
open scoped Classical Kronecker

variable {C D V E K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Fintype E] [DecidableEq E] [Field K] [Field Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] {N : Sites S I (fun _ => D)} {p : Σ v,I v}
  {d : ℕ} {π : Place Ω} {ρ : K →+* Ω}

structure FramedDepicts (π : Place Ω) (ρ : K →+* Ω) (a : ChartFrame D E Ω) (L : N.Numbered p)
    (q : Page d E K) : Prop where
  count : q.count = Fintype.card L.U.L.I
  copy : a.Holds π ρ (L.U.L.gate ∅) q.copy
  cell : ∀ (i : L.U.L.I) (j : Fin d), j.val = L.tag i → a.Holds π ρ (L.U.L.gate {i}) (q.cell j)

namespace FramedDepicts
variable {a : ChartFrame D E Ω} {L : N.Numbered p} {q : Page d E K}
  {M : Matrix (E × E) (E × E) K}

theorem whole (h : Fintype.card L.U.L.I = 1)
    (c : a.Holds π ρ (Register.control L.U.E L.U.E) M) :
    FramedDepicts π ρ a L (Page.whole (d := d) M) := by
  refine ⟨h.symm,?_,fun i _ _ => ?_⟩
  · rw [Grid.empty]
    exact c
  have t : ({i} : Finset L.U.L.I) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_singleton,h])
  rw [t,L.U.L.whole]
  exact c.whole

theorem initial (h : Fintype.card L.U.L.I = 1) (r : Fintype.card L.U.J = 1)
    (c : a.Holds π ρ (N.active p ⊗ₖ N.active p) M) :
    FramedDepicts π ρ a L (Page.whole (d := d) M) := by
  apply whole h
  obtain ⟨j,b⟩ := Fintype.card_eq_one_iff.mp r
  have a : (Finset.univ : Finset L.U.J) = {j} := by ext k; simp [b k]
  rw [← L.U.panel.total,a,Finset.sum_singleton] at c
  rw [Register.control,a,Finset.sum_singleton]
  exact c

theorem reset {α : Type} {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
    (H : Physical S) {J : Type} [Fintype J] {E₀ : J → Channel.Op D}
    (hr : RegisterAt A (R p) S (N.position p) (N.active p) E₀)
    (ht : A.double (R p) (flipGate (Equiv.prodComm D D)))
    (c : a.Holds π ρ (Register.control E₀ E₀) M) :
    FramedDepicts π ρ a (Numbered.atomic H (R := R) hr ht) (Page.whole (d := d) M) :=
  whole (Fintype.card_unit) c

theorem slot (h : FramedDepicts π ρ a L q) (j : Fin d) :
    a.Holds π ρ (L.U.L.gate (Depicts.portion L [j])) (q.slot j) := by
  rw [Page.slot,h.count]
  split
  · rename_i hj
    obtain ⟨i,e⟩ := Depicts.index (L := L) hj
    have r : Depicts.portion L [j] = {i} := by
      ext k
      simp only [Depicts.in_portion,List.mem_singleton,exists_eq_left,e,Finset.mem_singleton]
      exact ⟨fun x => (L.distinct x).symm,fun x => by rw [x]⟩
    rw [r]
    exact h.cell i j e
  rename_i hj
  have r : Depicts.portion L [j] = ∅ := by
    ext k
    simp only [Depicts.in_portion,List.mem_singleton,exists_eq_left,Finset.notMem_empty,iff_false]
    exact fun e => hj (e.symm ▸ L.range k)
  rw [r]
  exact h.copy

theorem mask (h : FramedDepicts π ρ a L q) (l : List (Fin d)) (z : l.Nodup) :
    a.Holds π ρ (L.U.L.gate (Depicts.portion L l)) (q.mask l) := by
  induction l with
  | nil =>
    have e : Depicts.portion L ([] : List (Fin d)) = ∅ := by
      ext i
      simp [Depicts.in_portion]
    simpa only [Page.mask,List.map_nil,List.prod_nil,Matrix.one_mul,e] using h.copy
  | cons k l ih =>
    rw [List.nodup_cons] at z
    have e : Depicts.portion L (k :: l) = Depicts.portion L [k] ∪ Depicts.portion L l := by
      ext i
      simp [Depicts.in_portion,or_and_right,exists_or]
    have r : Disjoint (Depicts.portion L [k]) (Depicts.portion L l) := by
      refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
      obtain ⟨j,f,g⟩ := (Depicts.in_portion (L := L) l i).mp h₂
      simp only [Depicts.in_portion,List.mem_singleton,exists_eq_left] at h₁
      exact z.1 ((Fin.ext (g.trans h₁.symm) : j = k) ▸ f)
    rw [Page.mask,List.map_cons,List.prod_cons,Matrix.mul_assoc,e,
      L.U.L.union L.U.panel.sectors r]
    exact (h.slot k).mul (ih z.2)

theorem split {α : Type} {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
    (h : FramedDepicts π ρ a L q) {i : L.U.L.I} {k : Fin d} (e : k.val = L.tag i)
    (s : L.U.Screened A R) (U : Grid.Cut L.U.L i)
    (hu : U.nextGrid.Ready (Grid.allowed (N.position p) S A (R p)))
    (hs : U.nextGrid.cost < L.U.L.cost)
    (c : a.Holds π ρ (U.nextGrid.gate {none}) M) :
    FramedDepicts π ρ a (L.factor s U hu hs) (q.split k M) := by
  refine ⟨?_,?_,?_⟩
  · change q.count + 1 = Fintype.card (added i)
    rw [h.count,added_card]
  · change a.Holds π ρ (U.nextGrid.gate ∅) q.copy
    rw [Grid.empty,← L.U.L.empty]
    exact h.copy
  intro x j
  change j.val = childTag i L.tag x → a.Holds π ρ (U.nextGrid.gate {x}) ((q.split k M).cell j)
  change added i at x
  rcases x with _|(_|x) <;> simp only [childTag,Page.split] <;> intro l
  · rw [ite_eq_left (Fin.ext (l.trans e.symm))]
    exact c
  · have ne : j ≠ k := fun y => (L.range i).ne (e.symm.trans ((congrArg Fin.val y.symm).trans l))
    rw [ite_eq_right ne,ite_eq_left (l.trans h.count.symm)]
    have b := U.nextGrid.paired L.U.panel.sectors none (some none) (by exact nofun)
    have joined := (congrArg (U.nextGrid.gate {none} * ·) U.joined.symm).trans b
    exact joined ▸ c.mul (h.cell i k e)
  have g : x.val ≠ i := by simpa only [Finset.mem_compl,Finset.mem_singleton] using x.property
  have ne : j ≠ k := fun y => g (L.distinct (l.symm.trans ((congrArg Fin.val y).trans e)))
  have n : j.val ≠ q.count := by rw [l,h.count]; exact (L.range _).ne
  rw [ite_eq_right ne,ite_eq_right n]
  exact (U.preserved x).symm ▸ h.cell x.val j l

omit [DecidableEq D] in
private theorem gate_reverse {s : N.Sources} {B : N.Numbered s.val}
    (he : N.e s.val = Equiv.refl D) (m : Finset B.U.L.I) :
    (B.reverse (t := s)).U.L.gate m = (B.U.L.gate m)ᵀ := by
  calc
    _ = mirror ((N.e s.val).prodCongr (N.e s.val)) (B.U.L.gate m) :=
      B.U.L.gate_turn (e := N.e s.val) (fun _ => rfl) m
    _ = _ := by rw [he]; rfl

theorem reverse {s : N.Sources} {B : N.Numbered s.val}
    (h : FramedDepicts π ρ a B q) (he : N.e s.val = Equiv.refl D) :
    FramedDepicts π ρ a.dual (B.reverse (t := s)) q.dual := by
  refine ⟨h.count,?_,?_⟩
  · exact (gate_reverse he (∅ : Finset B.U.L.I)).symm ▸ h.copy.transpose
  · intro j k eq
    exact (gate_reverse (B := B) he {j}).symm ▸ (h.cell j k eq).transpose

theorem forward {s : N.Sources} {B : N.Numbered s.val}
    (h : FramedDepicts π ρ a.dual (B.reverse (t := s)) q) (he : N.e s.val = Equiv.refl D) :
    FramedDepicts π ρ a B q.dual := by
  have gate (m : Finset B.U.L.I) : ((B.reverse (t := s)).U.L.gate m)ᵀ = B.U.L.gate m :=
    (congrArg Matrix.transpose (gate_reverse (B := B) he m)).trans (Matrix.transpose_transpose _)
  refine ⟨h.count,?_,?_⟩
  · exact a.dual_dual ▸ gate ∅ ▸ h.copy.transpose
  · intro j k eq
    exact a.dual_dual ▸ gate {j} ▸ (h.cell j k eq).transpose

end FramedDepicts

variable {a : (Σ v,I v) → ChartFrame D E Ω} {W W' : N.Scan}
  {q : (Σ v,I v) → Page d E K}

abbrev FramedRealizes (π : Place Ω) (ρ : K →+* Ω) (a : (Σ v,I v) → ChartFrame D E Ω)
    (W : N.Scan) (q : (Σ v,I v) → Page d E K) : Prop :=
  ∀ p, FramedDepicts π ρ (a p) (W.slot p) (q p)

theorem replay_framed_at {k : N.Numbered p} {new : Page d E K}
    (h : FramedRealizes π ρ a W q) (move : W.Replaces W' p k)
    (hnew : FramedDepicts π ρ (a p) k new)
    (paired : ∀ p,a (N.σ p) = (a p).dual) (physical : ∀ p,N.e p = Equiv.refl D) :
    FramedRealizes π ρ a W' (Page.replace (J := fun _ : Unit => Σ v,I v) (K := fun _ => K)
      (x := ()) q p (N.σ p) new) := by
  intro i
  by_cases hi : i = p
  · subst i
    simpa only [Page.replace,ite_true,move.here] using hnew
  by_cases hj : i = N.σ p
  · subst i
    rw [Page.replace,ite_eq_right hi,ite_eq_left rfl]
    by_cases hp : N.source p
    · let s : N.Sources := ⟨p,hp⟩
      change FramedDepicts π ρ (a (N.σ s.val)) (W'.slot (N.σ s.val)) new.dual
      rw [W'.dual,move.here,paired]
      exact (FramedDepicts.reverse (s := s) hnew (physical p))
    · let s : N.Sources := ⟨N.σ p,(N.opposite p).mpr hp⟩
      have hs : N.σ s.val = p := N.invol p
      have read : FramedDepicts π ρ (a s.val).dual ((W'.slot s.val).reverse (t := s)) new := by
        rw [← paired,← W'.dual,hs,move.here]
        exact hnew
      exact read.forward (physical s.val)
  rw [Page.replace,ite_eq_right hi,ite_eq_right hj,move.rest i hi hj]
  exact h i

end Holant.Pauli.Sites.Scan
