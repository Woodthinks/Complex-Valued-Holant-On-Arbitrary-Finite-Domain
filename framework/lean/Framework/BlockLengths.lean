import Framework.PackedStates

/-! Choose a bounded number of nonempty blocks and an ordering of all letters. Nullary labels use the empty family of blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {P : Type} {m : ℕ}

abbrev Letters (b : P → Fin m) := Σ i, Place (b i)

theorem lengths (a : 0<m) {n r : ℕ} (h : n ≤ r*m) :
    ∃ (v : ℕ) (b : Fin v → Fin m), v ≤ r ∧ (∑ j, ((b j).val+1))=n := by
  induction r generalizing n with
  | zero =>
    have t : n=0 := by simpa using h
    exact ⟨0,Fin.elim0,le_rfl,by rw [t];simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at h
    by_cases k : n ≤ m
    · by_cases u : n=0
      · exact ⟨0,Fin.elim0,Nat.zero_le _,by rw [u];simp⟩
      refine ⟨1,fun _ => ⟨n-1,by omega⟩,by omega,?_⟩
      rw [Finset.univ_unique,Finset.sum_singleton]
      exact Nat.sub_add_cancel (by omega)
    obtain ⟨v,b,vk,t⟩ := ih (n := n-m) (by omega)
    let y : Fin m := ⟨m-1,by omega⟩
    refine ⟨v+1,Fin.cons y b,Nat.succ_le_succ vk,?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,t,y]
    omega

structure Division (m n r : ℕ) where
  size : ℕ
  len : Fin size → Fin m
  width : size ≤ r
  port : Letters len ≃ Fin n

def divide (a : 0<m) {n r : ℕ} (h : n ≤ r*m) : Division m n r :=
  Classical.choice (by
    obtain ⟨v,b,k,u⟩ := lengths a h
    refine ⟨⟨v,b,k,Fintype.equivOfCardEq ?_⟩⟩
    simpa only [Letters,Place,Fintype.card_sigma,Fintype.card_fin] using u)

end Holant.Framework.Packing
