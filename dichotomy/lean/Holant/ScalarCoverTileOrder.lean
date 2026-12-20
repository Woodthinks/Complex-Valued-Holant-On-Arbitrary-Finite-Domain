import Holant.ChannelFlagRetainedAxis
import Holant.MachineTerminalTileCoordinates
import Holant.ScalarCoverPortOrder

/-! Change the finite order of local positions, their spin alphabets
and the orientation of each pure pair simultaneously. The resulting
matrix has the second endpoint as row, as in the fibre solver. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Oracle.Chart.Weyl Channel.Filtration.Data.PhysicalLayout
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)
  {Y Z : Type} (R : Y ≃ ↥s) (P : Z ≃ h.LeftOut s) (first : Z → Bool)

private def splitTips (Z : Type) : Z ⊕ Z ≃ Z × Bool :=
  ⟨Sum.elim (fun z => (z,false)) (fun z => (z,true)),
    fun z => if z.2 then .inr z.1 else .inl z.1,
    by rintro (z|z) <;> rfl,by rintro ⟨z,_|_⟩ <;> rfl⟩

private def turnTips : Z × Bool ≃ h.LeftOut s × Bool where
  toFun t := (P t.1,turn (first t.1) t.2)
  invFun t := (P.symm t.1,turn (first (P.symm t.1)) t.2)
  left_inv := by rintro ⟨i,b⟩; simp only [Equiv.symm_apply_apply,turn_twice]
  right_inv := by rintro ⟨i,b⟩; simp only [Equiv.apply_symm_apply,turn_twice]

def tileOrder : Y ⊕ Z ⊕ Z ≃ I :=
  (Equiv.sumCongr R ((splitTips Z).trans (turnTips P first))).trans r.position

variable {D₀ : Y → Type} {A H : Z → Type}
  (read : ∀ i,D (R i).val ≃ D₀ i)
  (left : ∀ j,D (h.tip (P j).val (first j)) ≃ A j)
  (right : ∀ j,D (h.tip (P j).val (!(first j))) ≃ H j)

def tileSpin : ∀ i,D (r.tileOrder R P first i) ≃ TileAxes D₀ A H i
  | .inl i => read i
  | .inr (.inl i) => left i
  | .inr (.inr i) => right i

def tileSource (a : ∀ i,D₀ i) (x : ∀ j,A j) (y : ∀ j,H j) : Config D :=
  (Weyl.positions (r.tileOrder R P first) (r.tileSpin R P first read left right)).symm
    (tileWord a x y)

def registerSource (a : ∀ i,D₀ i) : Slice D s :=
  (Weyl.positions (D:=fun i : s => D i.val) R read).symm a

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] in
theorem registerSource_apply (a : ∀ i,D₀ i) (i : Y) :
    registerSource R read a (R i) = (read i).symm (a i) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

variable {K : Type}

def turnPair (p : h.LeftOut s) (M : Matrix (D p.val.val.1) (D p.val.val.2) K)
    (b : Bool) : Matrix (D (h.tip p.val (!b))) (D (h.tip p.val b)) K :=
  match b with
  | false => Mᵀ
  | true => M

theorem turnPair_apply (p : h.LeftOut s) (M : Matrix (D p.val.val.1) (D p.val.val.2) K)
    (b : Bool) (z : Config D) :
    turnPair p M b (z (h.tip p.val (!b))) (z (h.tip p.val b)) =
      M (z p.val.val.1) (z p.val.val.2) := by
  cases b <;> rfl

variable (M : ∀ p : h.LeftOut s,Matrix (D p.val.val.1) (D p.val.val.2) K)

def tilePair (j : Z) : Matrix (H j) (A j) K :=
  (turnPair (P j) (M (P j)) (first j)).submatrix (right j).symm (left j).symm

theorem tilePair_nonzero [Zero K] (j : Z) (live : M (P j) ≠ 0) : tilePair P first left right M j ≠ 0 := by
  intro zero
  have gone : turnPair (P j) (M (P j)) (first j) = 0 := by
    ext i k
    obtain ⟨y,rfl⟩ := (right j).symm.surjective i
    obtain ⟨x,rfl⟩ := (left j).symm.surjective k
    exact congrArg (fun N : Matrix (H j) (A j) K => N y x) zero
  apply live
  generalize first j = b at gone
  cases b
  · exact Matrix.ext fun i k => congrArg (fun N => N k i) gone
  · exact gone

variable (a : ∀ i,D₀ i) (x : ∀ j,A j) (y : ∀ j,H j)

private theorem tileSource_apply (i : Y ⊕ Z ⊕ Z) :
    r.tileSpin R P first read left right i
      (r.tileSource R P first read left right a x y (r.tileOrder R P first i)) =
      tileWord a x y i :=
  congrFun ((Weyl.positions (r.tileOrder R P first) (r.tileSpin R P first read left right)).apply_symm_apply
    (tileWord a x y)) i

theorem tileSource_restrict :
    (fun i : s => r.tileSource R P first read left right a x y i.val) = registerSource R read a := by
  funext i
  obtain ⟨j,rfl⟩ := R.surjective i
  rw [registerSource_apply]
  exact (read j).eq_symm_apply.mpr (r.tileSource_apply R P first read left right a x y (.inl j))

theorem tileSource_pair (j : Z) :
    let z := r.tileSource R P first read left right a x y
    M (P j) (z (P j).val.val.1) (z (P j).val.val.2) =
      tilePair P first left right M j (y j) (x j) := by
  let z := r.tileSource R P first read left right a x y
  have l : z (h.tip (P j).val (first j)) = (left j).symm (x j) :=
    (left j).eq_symm_apply.mpr (r.tileSource_apply R P first read left right a x y (.inr (.inl j)))
  have t : z (h.tip (P j).val (!(first j))) = (right j).symm (y j) :=
    (right j).eq_symm_apply.mpr (r.tileSource_apply R P first read left right a x y (.inr (.inr j)))
  exact (turnPair_apply (P j) (M (P j)) (first j) z).symm.trans
    (congrArg₂ (turnPair (P j) (M (P j)) (first j)) t l)

theorem tileSource_factor [Fintype Z] [CommMonoid K]
    (g : Config D → K) (reg : Slice D s → K) (c : K)
    (factor : ∀ z,g z = c * (reg (fun i => z i.val) *
      ∏ p : h.LeftOut s,M p (z p.val.val.1) (z p.val.val.2))) :
    g (r.tileSource R P first read left right a x y) =
      c * (reg (registerSource R read a) * ∏ j,tilePair P first left right M j (y j) (x j)) := by
  rw [factor,r.tileSource_restrict R P first read left right a x y]
  apply congrArg (fun u => c * (reg (registerSource R read a) * u))
  symm
  exact Fintype.prod_equiv P _ _ (fun j => (r.tileSource_pair R P first read left right M a x y j).symm)

omit [Fintype I] [∀ i,Nonempty (D i)] in
/-- The old local test only changes the numbering of the registered
letters. Zero padding is harmless because it contributes a zero probe. -/
theorem registerSource_tested [Field K] [Fintype Y] [DecidableEq Y]
    [∀ i,Fintype (D₀ i)] {J : ↥s → Type} {J₀ : Y → Type}
    {Q : ∀ i : s,J i → Relay.Label (D i.val) K}
    {Q₀ : ∀ i,J₀ i → Relay.Label (D₀ i) K}
    {reg : Slice D s → K} (test : Tested Q reg)
    (fit : ∀ i j,Q₀ i j = 0 ∨ ∃ k,Q (R i) k =
      (Q₀ i j).submatrix ((read i).prodCongr (read i)) ((read i).prodCongr (read i))) :
    Tested Q₀ (fun a => reg (registerSource R read a)) := by
  obtain ⟨g,hg,unit⟩ := test
  let order := Weyl.positions (D:=fun i : s => D i.val) R read
  have law := ProductTest.pad (D:=fun i : s => D i.val) (A:=D₀)
    (P:=Q₀) (Q:=Q) (x:=reg) (y:=g) R read hg fit
  exact ⟨g ∘ order.symm,law,(reindexed_dot order reg g).trans unit⟩

end Holant.Pauli.Change.Ready.Retained
