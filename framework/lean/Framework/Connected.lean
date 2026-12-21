import Framework.Sectors

/-! The two global sectors on a connected component. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Realification
open Bond
open scoped ComplexConjugate

variable {I V E D : Type} {r : I → ℕ} (G : Wiring r V E Empty)

def Connected : Prop :=
  ∀ s : V → Bool, (∀ e, s (owner G (e,true)) = s (owner G (e,false))) →
    ∃ b, ∀ v, s v = b

def opposite (s : V → Bool) := fun i => !(s i)

variable {G} {W : E → Wire} {s t : V → Bool}

theorem Valid.flip (a : Valid G W s) : Valid G W (opposite s) := by
  intro e
  rw [opposite,opposite,Wire.next_flip,a e]

theorem alternatives (c : Connected G) (a : Valid G W s) (b : Valid G W t) :
    t = s ∨ t = opposite s := by
  have e : ∀ e, (s (owner G (e,true)) ^^ t (owner G (e,true))) =
      (s (owner G (e,false)) ^^ t (owner G (e,false))) := by
    intro e
    rw [a e,b e]
    cases W e <;> simp [Wire.next]
  obtain ⟨q,hq⟩ := c (fun v => s v ^^ t v) e
  cases q
  · left
    funext v
    have h := hq v
    cases hs : s v <;> cases ht : t v <;> simp_all
  · right
    funext v
    have h := hq v
    unfold opposite
    cases hs : s v <;> cases ht : t v <;> simp_all

variable (G) (f : (i : I) → (Fin (r i) → D) → ℂ)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype D]

def mixed (s : V → Bool) := ∑ x : E → D, original G f s x
def contribution (W : E → Wire) (s : V → Bool) := mixed G f s * multiplier G W s

omit [DecidableEq V] in
theorem mixed_conj (s : V → Bool) :
    mixed G f (opposite s) = conj (mixed G f s) := by
  simp only [mixed,original,opposite,flip,map_prod,map_sum]

omit [DecidableEq V] in
theorem term_conj (W : E → Wire) (s : V → Bool) :
    contribution G f W (opposite s) = conj (contribution G f W s) := by
  rw [contribution,contribution,mixed_conj,map_mul]
  simp only [multiplier,opposite,Wire.phase_flip,map_prod]

variable [DecidableEq D]

theorem sector_sum (W : E → Wire) [DecidablePred (Valid G W)] :
    answer G f W = ∑ s : V → Bool, if Valid G W s then contribution G f W s else 0 := by
  rw [states]
  simp only [group_by_vertex,Finset.sum_mul,mul_assoc]
  calc
    _ = ∑ x : E → D, ∑ s : V → Bool, original G f s x *
        (if Valid G W s then multiplier G W s else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, group_by_edge]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul,mul_ite,mul_zero,contribution,mixed]

theorem inconsistent (h : ¬∃ s, Valid G W s) : answer G f W = 0 := by
  classical
  rw [sector_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [show ¬ Valid G W i from fun e => h ⟨i,e⟩]

variable [Nonempty V]

theorem two_sectors (c : Connected G) (a : Valid G W s) :
    answer G f W = ((2 * (contribution G f W s).re : ℝ) : ℂ) := by
  classical
  let choose : Bool → (V → Bool) := fun b => if b then opposite s else s
  have ne : opposite s ≠ s := by
    intro h
    have e := congrFun h (Classical.arbitrary V)
    simp [opposite] at e
  have inj : Function.Injective choose := by
    intro i j
    cases i <;> cases j <;> simp [choose,ne,ne.symm]
  rw [sector_sum,← Complex.add_conj,← term_conj]
  have eq : (∑ b : Bool, contribution G f W (choose b)) =
      contribution G f W s + contribution G f W (opposite s) := by
    rw [Fintype.sum_bool,add_comm]
    rfl
  rw [← eq]
  symm
  apply Fintype.sum_of_injective choose inj
  · intro t ht
    have bad : ¬ Valid G W t := by
      intro g
      apply ht
      rcases alternatives c a g with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    simp [bad]
  · intro b
    cases b <;> simp [choose,a,a.flip]

end Holant.Framework.Realification
