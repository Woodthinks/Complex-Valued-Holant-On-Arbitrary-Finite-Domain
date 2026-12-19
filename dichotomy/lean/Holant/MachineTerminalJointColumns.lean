import Holant.MachineTerminalJointQuery

/-! Enumerate the word coordinates of the searched frame in the rank
index used by the local coefficient reader. The enumeration depends only
on the recovered shape and has no numerical choice of basis. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {J : X → Type} [∀ x, Field (J x)] {e : Index J}
  {P : ∀ x, Matrix D D (J x)} {Q : ∀ x, I → Matrix (D × D) (D × D) (J x)}

structure Column (enc : X → Oracle.Word) (e : Index J)
    (P : ∀ x, Matrix D D (J x)) where
  size : X → Fin (Fintype.card D + 1)
  U : ∀ x, Matrix D (SectorCarrier (size x)) (J x)
  V : ∀ x, Matrix (SectorCarrier (size x)) D (J x)
  known : Tests enc size
  left : ∀ r, MatRead (fun x : {x // size x = r} => enc x.val) (e.pull Subtype.val)
    (fun x => (U x.val).submatrix id (Equiv.cast (congrArg SectorCarrier x.property.symm)))
  right : ∀ r, MatRead (fun x : {x // size x = r} => enc x.val) (e.pull Subtype.val)
    (fun x => (V x.val).submatrix (Equiv.cast (congrArg SectorCarrier x.property.symm)) id)
  project : ∀ x, U x * V x = P x
  inverse : ∀ x, V x * U x = 1

def sectorFrames {R : ∀ x, Fin b → Matrix D D (J x)}
    (F : ∀ j, Column enc e (fun x => R x j)) : SectorFrames enc e R where
  size x j := (F j).size x
  U x j := (F j).U x
  V x j := (F j).V x
  readSize j := (F j).known
  readU j := (F j).left
  readV j := (F j).right
  projection x j := (F j).project x
  inverse x j := (F j).inverse x

namespace Book
variable (B : Book d enc e P Q)

def rank (x : X) : Fin (Fintype.card D + 1) := ⟨(P x).rank,Nat.lt_succ_of_le (rank_le_card_width _)⟩

theorem dimension (x : X) : (rank (P:=P) x).val = Fintype.card (ShapeWord (B.shape x)) :=
  rank_of_paired_frame (B.fit x).project (B.fit x).inverse

include B in
theorem knownRank : Tests enc (rank (P:=P)) := by
  refine (B.known.map fun t => (⟨min (Fintype.card (ShapeWord t)) (Fintype.card D),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (Fintype.card D + 1))).cong ?_
  intro x
  apply Fin.ext
  change min _ _ = _
  rw [← B.dimension]
  exact Nat.min_eq_left (Nat.le_of_lt_succ (rank (P:=P) x).isLt)

def enumerate (r : Fin (Fintype.card D + 1)) (s : Shape I d)
    (eq : r.val = Fintype.card (ShapeWord s)) : SectorCarrier r ≃ ShapeWord s :=
  Fintype.equivOfCardEq (by simp [SectorCarrier,eq])

def letters (x : X) := enumerate (rank (P:=P) x) (B.shape x) (B.dimension x)

def column : Column enc e P where
  size := rank
  U x := (B.U x).submatrix id (B.letters x)
  V x := (B.V x).submatrix (B.letters x) id
  known := B.knownRank
  project x := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ (B.letters x).bijective,(B.fit x).project,Matrix.submatrix_id_id]
  inverse x := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,(B.fit x).inverse,Matrix.submatrix_one_equiv]
  left := by
    intro r a i
    apply (B.known.read (fun x : {x // rank (P:=P) x = r} => x.val) (.identity _)).casesOn
    intro t
    by_cases h : r.val = Fintype.card (ShapeWord t)
    · refine ((B.left t a (enumerate r t h i)).read
        (fun x : {x : {x // rank (P:=P) x = r} // B.shape x.val = t} => ⟨x.val.val,x.property⟩) (.identity _)).cong ?_
      rintro ⟨⟨x,hx⟩,ht⟩
      change B.shape x = t at ht
      subst r t
      rfl
    · refine (Builds.const _ []).congr ?_
      rintro ⟨⟨x,hx⟩,ht⟩
      change B.shape x = t at ht
      subst r t
      exact (h (B.dimension x)).elim
  right := by
    intro r i a
    apply (B.known.read (fun x : {x // rank (P:=P) x = r} => x.val) (.identity _)).casesOn
    intro t
    by_cases h : r.val = Fintype.card (ShapeWord t)
    · refine ((B.right t (enumerate r t h i) a).read
        (fun x : {x : {x // rank (P:=P) x = r} // B.shape x.val = t} => ⟨x.val.val,x.property⟩) (.identity _)).cong ?_
      rintro ⟨⟨x,hx⟩,ht⟩
      change B.shape x = t at ht
      subst r t
      rfl
    · refine (Builds.const _ []).congr ?_
      rintro ⟨⟨x,hx⟩,ht⟩
      change B.shape x = t at ht
      subst r t
      exact (h (B.dimension x)).elim

end Book
end Holant.Oracle.Chart.JointFrame
