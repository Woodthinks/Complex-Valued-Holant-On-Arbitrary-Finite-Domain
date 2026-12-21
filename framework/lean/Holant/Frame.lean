import Holant.Rotation

/-! Local changes of basis on arbitrary open diagrams. Each internal edge
contracts a pair of dual frames. External frames remain in the result. -/

set_option autoImplicit false
noncomputable section
namespace Holant
namespace Wiring
variable {I V E B D : Type} {r : I → ℕ} (G : Wiring r V E B)

abbrev Slots (D : Type) := (v : V) → Fin (r (G.label v)) → D

def atEnd (y : G.Slots D) (p : (E × Bool) ⊕ B) : D :=
  let s := G.pin.symm p
  y s.1 s.2

theorem atEnd_pin (y : G.Slots D) (v : V) (j : Fin (r (G.label v))) :
    G.atEnd y (G.pin ⟨v,j⟩) = y v j := by
  unfold atEnd
  rw [Equiv.symm_apply_apply]

theorem atEnd_port (u : E → D) (x : B → D) (p : (E × Bool) ⊕ B) :
    G.atEnd (G.port u x) p = Sum.elim (fun i : E × Bool => u i.1) x p := by
  simp [atEnd, port]

def readInside (y : G.Slots D) : E → D := fun e => G.atEnd y (.inl (e,false))
def readOutside (y : G.Slots D) : B → D := fun b => G.atEnd y (.inr b)

theorem agrees (y : G.Slots D) :
    (∀ e, G.atEnd y (.inl (e,true)) = G.atEnd y (.inl (e,false))) ↔
    G.port (G.readInside y) (G.readOutside y) = y := by
  constructor
  · intro h
    suffices he : ∀ p, G.atEnd (G.port (G.readInside y) (G.readOutside y)) p = G.atEnd y p by
      funext v j
      simpa only [atEnd_pin] using he (G.pin ⟨v,j⟩)
    intro p
    rw [atEnd_port]
    rcases p with ⟨e,_|_⟩|b
    · rfl
    · exact (h e).symm
    · rfl
  · intro h e
    have t := congrArg (fun p => G.atEnd p (.inl (e,true))) h
    rw [atEnd_port] at t
    exact t.symm

variable (K : ∀ i, Fin (r i) → D → D → ℂ)

def onSlot (p : (E × Bool) ⊕ B) :=
  let s := G.pin.symm p
  K (G.label s.1) s.2

theorem onSlot_pin (v : V) (j : Fin (r (G.label v))) :
    G.onSlot K (G.pin ⟨v,j⟩) = K (G.label v) j := by
  unfold onSlot
  rw [Equiv.symm_apply_apply]

def outside : B → D → D → ℂ := fun b => G.onSlot K (.inr b)

variable [Fintype D] [DecidableEq D]
def Paired : Prop := ∀ (e : E) (i j : D),
  (∑ k, G.onSlot K (.inl (e,true)) k i * G.onSlot K (.inl (e,false)) k j) =
  if i = j then 1 else 0

variable [Fintype V] [Fintype E] [Fintype B]

omit [Fintype D] [DecidableEq D] in
theorem rearrange (u : E → D) (x : B → D) (y : G.Slots D) :
    (∏ v, ∏ j, K (G.label v) j (G.port u x v j) (y v j)) =
    (∏ e, G.onSlot K (.inl (e,true)) (u e) (G.atEnd y (.inl (e,true))) *
      G.onSlot K (.inl (e,false)) (u e) (G.atEnd y (.inl (e,false)))) *
    ∏ b, G.outside K b (x b) (G.readOutside y b) := by
  let f : (E × Bool) ⊕ B → ℂ := fun p =>
    G.onSlot K p (Sum.elim (fun i : E × Bool => u i.1) x p) (G.atEnd y p)
  trans ∏ p, f p
  · rw [← G.pin.prod_comp, Fintype.prod_sigma]
    simp only [f, atEnd_pin, onSlot_pin, port]
  · rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    rfl

variable [DecidableEq E] [DecidableEq B]

theorem sum_kernel (h : G.Paired K) (x : B → D) (y : G.Slots D) :
    (∑ u : E → D, ∏ v, ∏ j, K (G.label v) j (G.port u x v j) (y v j)) =
    ∑ z : B → D, ∑ u : E → D,
      if G.port u z = y then ∏ b, G.outside K b (x b) (z b) else 0 := by
  have hz (z : B → D) (u : E → D) (he : G.port u z = y) :
      z = G.readOutside y ∧ u = G.readInside y := by
    subst y
    exact ⟨funext fun b => (G.atEnd_port u z (.inr b)).symm,
      funext fun e => (G.atEnd_port u z (.inl (e,false))).symm⟩
  conv_rhs =>
    rw [Fintype.sum_eq_single (G.readOutside y) (by
      intro z hne
      exact Finset.sum_eq_zero fun u _ => ite_eq_right (fun e => hne (hz z u e).1))]
    rw [Fintype.sum_eq_single (G.readInside y) (by
      intro u hne
      exact ite_eq_right (fun e => hne (hz _ u e).2))]
  simp only [rearrange, ← Finset.sum_mul]
  have he := Fintype.prod_sum (κ := fun _ : E => D) (fun e i =>
    G.onSlot K (.inl (e,true)) i (G.atEnd y (.inl (e,true))) *
    G.onSlot K (.inl (e,false)) i (G.atEnd y (.inl (e,false))))
  rw [← he]
  unfold Paired at h
  simp only [h, Fintype.prod_ite_zero, Finset.prod_const_one, agrees, ite_mul, one_mul, zero_mul]

omit [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem scaled (f : (i : I) → (Fin (r i) → D) → ℂ) (c : I → ℂ) (x : B → D) :
    G.eval (fun i t => c i * f i t) x = (∏ v, c (G.label v)) * G.eval f x := by
  simp only [eval,term,Finset.prod_mul_distrib, Finset.mul_sum]

theorem frames (h : G.Paired K) (f : (i : I) → (Fin (r i) → D) → ℂ)
    (x : B → D) :
    G.eval (fun i t => ∑ y, f i y * ∏ j, K i j (t j) (y j)) x =
    ∑ z : B → D, G.eval f z * ∏ b, G.outside K b (x b) (z b) := by
  classical
  unfold eval term
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_kernel G K h]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  simp [Finset.sum_mul]

end Wiring
end Holant
