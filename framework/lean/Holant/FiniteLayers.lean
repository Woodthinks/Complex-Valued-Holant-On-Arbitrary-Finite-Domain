import Holant.Words

/-! A finite set of tensor degrees determines the entire scalar-saturated
cone of a fixed supply. This does not restrict the degree of queries. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

variable {I : Type} [Fintype I]

def Test (S : Set (I → ℂ)) :=
  (n : ℕ) × (layer S n).dualAnnihilator

def Test.poly {S : Set (I → ℂ)} (e : Test S) :=
  (power_functional e.1 e.2.val).choose

theorem Test.eval {S : Set (I → ℂ)} (e : Test S) (v : I → ℂ) :
    MvPolynomial.eval v e.poly = e.2.val (power e.1 v) :=
  (power_functional e.1 e.2.val).choose_spec _

theorem test_cone (S : Set (I → ℂ)) (v : I → ℂ) :
    v ∈ cone S ↔ ∀ e : Test S, MvPolynomial.eval v e.poly = 0 := by
  simp only [Test.eval]
  constructor
  · intro h e
    exact (Submodule.mem_dualAnnihilator _).mp e.2.property _ (power_mem_layer h _)
  intro h
  apply mem_cone_of_powers
  intro n
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := layer S n),
    Submodule.mem_dualCoannihilator]
  exact fun f hf => h ⟨n,⟨f,hf⟩⟩

theorem finite_layers (S : Set (I → ℂ)) :
    ∃ t : Finset ℕ, ∀ v, v ∈ cone S ↔ ∀ n ∈ t, power n v ∈ layer S n := by
  obtain ⟨s,h⟩ := Directed.finite_zero_subfamily (@Test.poly I _ S)
  refine ⟨s.image (fun e => e.1),fun v => ⟨fun hv n _ => power_mem_layer hv n,?_⟩⟩
  intro he
  rw [test_cone,h (MvPolynomial.eval v)]
  intro e hmem
  rw [Test.eval]
  exact (Submodule.mem_dualAnnihilator _).mp e.2.property _
    (he _ (Finset.mem_image_of_mem (fun j : Test S => j.1) hmem))

theorem dense_open_cover {X : Type} (p : X → I → ℂ) (f : X → (I → ℂ) → ℂ)
    (hr : ∀ x, Regular (f x)) (hn : ∀ x, f x (p x) ≠ 0) :
    ∃ s : Finset X, ∀ x, ∃ y ∈ s, f y (p x) ≠ 0 := by
  classical
  unfold Regular at hr
  choose g hg using hr
  obtain ⟨s,h⟩ := Directed.finite_zero_subfamily g
  refine ⟨s,fun x => ?_⟩
  by_contra! he
  have ha := (h (MvPolynomial.eval (p x))).mpr (fun y hy => (hg y _).trans (he y hy))
  exact hn x ((hg x _).symm.trans (ha x))

end Holant.Interpolation
