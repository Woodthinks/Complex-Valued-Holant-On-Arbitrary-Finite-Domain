import Framework.Marginal

/-! A split survives a partial trace on the other legs. If the retained
legs already split from the rest, any nonzero trace reflects their splits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Ports
variable {A D : Type} [DecidableEq A]
variable {s t : Finset A} {f : Table A D}
variable {J : Type} [Fintype J]

def close (t : Finset A) (f : Table A D) (b : J → A → D) (x : A → D) :=
  ∑ j, f (paste t x (b j))

theorem Sep.close (h : Sep f s) (le : s ⊆ t) (b : J → A → D) :
    Sep (Ports.close t f b) s := by
  have e (x y u v : A → D) :
      paste s (paste t x u) (paste t y v) = paste t (paste s x y) v := by
    funext i
    by_cases hi : i ∈ s
    · simp [paste,hi,le hi]
    · simp [paste,hi]
  intro x y
  unfold Ports.close
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h,e,e]

theorem Sep.restore (ht : Sep f t) (le : s ⊆ t) (b : J → A → D)
    (nz : Ports.close t f b ≠ 0) (h : Sep (Ports.close t f b) s) : Sep f s := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp nz
  change Ports.close t f b u ≠ 0 at hu
  have eq : (fun x => Ports.close t f b u * f x) =
      fun x => Ports.close t f b x * f (paste t u x) := by
    funext x
    unfold Ports.close
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have a : paste t x (paste t u (b j)) = paste t x (b j) := by
      funext i; by_cases hi : i ∈ t <;> simp [paste,hi]
    have c : paste t (paste t u (b j)) x = paste t u x := by
      funext i; by_cases hi : i ∈ t <;> simp [paste,hi]
    rw [mul_comm,ht,a,c]
  apply Sep.unscale hu
  rw [eq]
  apply h.mul
  have e (x y : A → D) : paste t u (paste s x y) = paste t u y := by
    funext i
    by_cases hi : i ∈ s
    · simp [paste,le hi]
    · simp [paste,hi]
  intro x y
  dsimp only
  rw [e,e,mul_comm]

variable [Fintype A] [Fintype D] [Nonempty D]

theorem card_ne (A D : Type) [DecidableEq A] [Fintype A] [Fintype D] [Nonempty D] :
    (Fintype.card (A → D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

omit [Nonempty D] in
theorem trace_cut (f : Table A D) (le : t ⊆ s) :
    close (both t) (marginal f s) (fun b : A → D => pair b b) =
      fun x => (Fintype.card (A → D) : ℂ) * marginal f t x :=
  funext (partial_trace f le)

theorem reduce_cut {a : Finset (A × Bool)} (le : t ⊆ s) (sub : a ⊆ both t)
    (h : Sep (marginal f s) a) : Sep (marginal f t) a := by
  have k := h.close sub (fun b : A → D => pair b b)
  rw [trace_cut f le] at k
  exact Sep.unscale (card_ne A D) k

theorem lift_cut {a : Finset (A × Bool)} (nz : f ≠ 0) (le : t ⊆ s) (sub : a ⊆ both t)
    (ht : Sep (marginal f s) (both t)) (h : Sep (marginal f t) a) :
    Sep (marginal f s) a := by
  apply ht.restore sub (fun b : A → D => pair b b)
  · rw [trace_cut f le]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (marginal_ne t nz)
    exact fun z => mul_ne_zero (card_ne A D) hx (congrFun z x)
  · rw [trace_cut f le]
    exact h.scale

end Holant.Framework.Ports
