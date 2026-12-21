import Framework.Charges

/-! A charge equality gives a concrete matching of port lists after
adjoining finitely many dual pairs on the two sides. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Charge
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
variable {τ : I → I} {x : A → I} {y : B → I}

def pairs (τ : I → I) (x : A → I) := Sum.elim x (τ ∘ x)

omit [Fintype I] in
theorem free (h : Function.Involutive τ) (x : A → I) : total τ (pairs τ x)=0 := by
  rw [pairs,concat,cancel τ h,add_neg_cancel]

theorem balance (h : Function.Involutive τ) (k : total τ x=total τ y) :
    ∃ n : I → ℤ, ∀ i, (number x i:ℤ) - number y i=n i+n (τ i) := by
  let d := fun i => (number x i:ℤ) - number y i
  let e := Fintype.equivFin I
  refine ⟨fun i => if τ i=i then d i / 2 else if e i < e (τ i) then d i else 0, fun i => ?_⟩
  change d i=_
  by_cases g : τ i=i
  · have p := congrArg (fun a : Group I => a.2 i) k
    simp only [parity τ _ g] at p
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) 2).mp (by
      simp only [d,Int.cast_sub,Int.cast_natCast,p,sub_self])
    simp only [g,↓reduceIte]
    omega
  have p := congrArg (fun a : Group I => a.1 i) k
  simp only [signed τ h] at p
  have t : d (τ i) = d i := by unfold d;omega
  have ne : e i ≠ e (τ i) := fun z => g (e.injective z.symm)
  simp only [h i,t,ite_eq_right g,ite_eq_right (Ne.symm g)]
  rcases ne.lt_or_gt with m|m <;> simp [m,not_lt_of_ge m.le]

abbrev Packet {I : Type} (n : I → ℕ) := (i : I) × Fin (n i)

theorem padding (h : Function.Involutive τ) (k : total τ x=total τ y) :
    ∃ (m n : I → ℕ) (u : Packet m → I) (v : Packet n → I)
      (e : (A ⊕ Packet m ⊕ Packet m) ≃ (B ⊕ Packet n ⊕ Packet n)),
      Sum.elim y (pairs τ v) ∘ e=Sum.elim x (pairs τ u) := by
  obtain ⟨z,t⟩ := balance h k
  obtain ⟨u,hu⟩ := spell (fun i => (-z i).toNat)
  obtain ⟨v,hv⟩ := spell (fun i => (z i).toNat)
  refine ⟨_,_,u,v,shuffle ?_⟩
  intro i
  simp only [pairs,multiplicity,flipped τ h,hu,hv]
  have := t i
  omega

end Holant.Framework.Charge
