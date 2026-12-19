import Holant.ChannelFlagWalkLabels

/-! A bounded projective exponent controls the number of path classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset Gauge Pauli Pauli.FiniteForm
open scoped Classical

def capBound (M : Menu) (d : ℕ) := (M.finite.toFinset.card + 1) ^ (d*d)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem bounded_form {M : Menu} {d : ℕ} (hd : Fintype.card Y ≤ d) :
    Fintype.card ((Y × Y) → ↥M.finite.toFinset) ≤ capBound M d := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,capBound]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul hd hd))

theorem unframe {V : Rot Y} {A B : Op Y} (h : V.val * A * V.valᴴ = V.val * B * V.valᴴ) :
    A = B := by
  have e (C : Op Y) : V.valᴴ * (V.val * C * V.valᴴ) * V.val = C := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rot_left,Matrix.one_mul,
      Matrix.mul_assoc,rot_left,Matrix.mul_one]
  exact (e A).symm.trans ((congrArg (fun C => V.valᴴ * C * V.val) h).trans (e B))

namespace Network
variable {J : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  (A : Network ℂ X) {d n : ℕ}


def scaled : Prop :=
  ∀ i B,A.path i i B → ∃ a : ℂ,a ≠ 0 ∧ (a • B.val)ᴴ * (a • B.val) = 1

theorem cap_of_system (hs : A.scaled) (hn : A.order n) (i : J) [Nonempty (X i)]
    (hd : Fintype.card (X i) ≤ d) {M : Menu} (hm : ProjectiveCover M (X i) n) :
    A.Cap i (capBound M d) := by
  obtain ⟨V,_,hV⟩ := hm _ Unit (fun _ => ()) (A.loop_system hn i)
    (fun _ _ _ _ _ _ _ => rfl)
  have codes (B : {B // A.path i i B}) :
      ∃ a : ℂ,a ≠ 0 ∧ ∀ x y,(V.val * (a • B.val.val) * V.valᴴ) x y ∈ M.values := by
    obtain ⟨c,hc,hu⟩ := hs _ _ B.property
    obtain ⟨b,hb,_,_,he⟩ := hV _ ⟨hu,B.val,B.property,c,rfl⟩
    exact ⟨b*c,mul_ne_zero hb hc,by rw [← smul_smul];exact he⟩
  choose a ha he using codes
  let code : {B // A.path i i B} → X i × X i → ↥M.finite.toFinset :=
    fun B x => ⟨_,M.finite.mem_toFinset.mpr (he B x.1 x.2)⟩
  obtain ⟨s,hc,hrep⟩ := finite_codes (A.path i i)
    (fun B C => ∃ t : ℂ,B.val = t • C.val) code (fun B C heq => by
      have e : a B • B.val.val = a C • C.val.val := by
        apply unframe (V := V)
        ext x y
        exact congrArg Subtype.val (congrFun heq (x,y))
      refine ⟨(a B)⁻¹ * a C,?_⟩
      rw [← smul_smul,← e,inv_smul_smul₀ (ha B)])
  exact ⟨s,hc.trans (bounded_form hd),hrep⟩

theorem limit (d n : ℕ) (hn : 0 < n) :
    ∃ b : ℕ,2 ≤ b ∧ ∀ {J : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
      (A : Network ℂ X), A.scaled → A.order n → (∀ i,Fintype.card (X i) ≤ d) →
        A.Limited b := by
  obtain ⟨M,hM⟩ := uniform_projective d n
  refine ⟨max 2 (capBound M d),le_max_left _ _,?_⟩
  intro J X _ _ A hs he hd
  apply A.limited_of_cap
  intro i
  cases isEmpty_or_nonempty (X i) with
  | inl h =>
    exact ⟨{Map.refl _ _},by simp,fun B _ =>
      ⟨_,mem_singleton_self _,1,by ext j; exact isEmptyElim j⟩⟩
  | inr h =>
    obtain ⟨s,ht,hq⟩ := A.cap_of_system hs he i (hd i) (hM _ _ (hd i) hn le_rfl)
    exact ⟨s,ht.trans (le_max_right _ _),hq⟩

end Network
end Holant.Channel.Filtration.Link
