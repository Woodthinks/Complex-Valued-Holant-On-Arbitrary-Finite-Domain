import Framework.CubeLabel

/-! Boundary symmetries of the cube over an arbitrary larger alphabet.
An unused state can occur on a bare wire. Multiplication of two
binary lifts isolates the wire and allows any permutation there. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace Holant.Framework.BinaryCode
open Structure Ports
variable {D V E B : Type} [DecidableEq D] (e : K ↪ D)

theorem local_code (l : (alphabet e).Label) (π : D → K)
    (x : Fin ((alphabet e).degree l) → D) (a : (alphabet e).table l x ≠ 0) :
    π ∘ x ∈ codes e l := by
  cases l with
  | none =>
    change Fin 2 → D at x
    change π (x 0)=π (x 1)
    simp only [Alphabet.table,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at a
    exact congrArg π a
  | some i =>
    obtain ⟨u,b,rfl⟩ := (support e).mp a
    exact affine e π b

theorem local_symm (l : (alphabet e).Label) {w} (k : w ∈ codes e l)
    (p : Equiv.Perm D) (a : p = flip e ∨ l=none ∨ w=0)
    (x : Fin ((alphabet e).degree l) → D) :
    (alphabet e).table l (act p w x) = (alphabet e).table l x := by
  cases l with
  | none =>
    change Fin 2 → K at w
    change Fin 2 → D at x
    have g : w 0=w 1 := k
    change (if act p w x 0=act p w x 1 then (1 : ℂ) else 0) =
      (if x 0=x 1 then 1 else 0)
    simp only [act_apply,g]
    by_cases b : w 1=1 <;> simp [b]
  | some i =>
    rcases a with rfl|z|rfl
    · exact invariant e w k x
    · cases z
    · rw [act_zero]

/-- Localizing a binary shift to sites carrying an exterior state.
At a cube vertex there are no such sites. -/
theorem outer (l : (alphabet e).Label) {w} (k : w ∈ codes e l)
    {t : D} (out : t ∉ Set.range e) (p : Equiv.Perm D)
    (x : Fin ((alphabet e).degree l) → D) (a : (alphabet e).table l x ≠ 0)
    (y : Fin ((alphabet e).degree l) → D) :
    let π : D → K := fun d => if d=t then 1 else 0
    (alphabet e).table l (act p (w*(π ∘ x)) y) = (alphabet e).table l y := by
  let π : D → K := fun d => if d=t then 1 else 0
  cases l with
  | none =>
    change Fin 2 → K at w
    change Fin 2 → D at x
    have g : w 0=w 1 := k
    have f : π (x 0)=π (x 1) := local_code e none π x a
    apply local_symm e none (w := w*(π ∘ x)) _ p (.inr (.inl rfl))
    exact congrArg₂ (fun a b : K => a*b) g f
  | some i =>
    obtain ⟨u,b,rfl⟩ := (support e).mp a
    change Fin 8 → K at w
    have z : w*(π ∘ (e ∘ u))=0 := by
      funext j
      have ne : e (u j) ≠ t := fun d => out ⟨_,d⟩
      simp [π,ne]
    change Fin 8 → D at y
    change indicator e (act p (w*(π ∘ (e ∘ u))) y) = indicator e y
    rw [z,act_zero]

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype B] [Fintype D]
variable (G : Wiring (alphabet e).degree V E B) {x : B → D}
variable [DecidableEq B] {i j : B}

omit [Fintype B] [DecidableEq B] in
theorem labels (π : D → K) (a : G.eval (alphabet e).table x ≠ 0) :
    π ∘ x ∈ boundary G (codes e) := by
  obtain ⟨u,k⟩ := term_exists G _ a
  apply (member G _).mpr
  refine ⟨π ∘ u,fun v => ?_⟩
  rw [port_map]
  exact local_code e _ _ _ (k v)

theorem same (n : i ≠ j) (z : bits {i,j} ∈ boundary G (codes e))
    (a : G.eval (alphabet e).table x ≠ 0) : x i=x j := by
  let π : D → K := fun d => if d=x i then 1 else 0
  have b := ((dual_boundary G _ (dual_codes e)).tied n).mp z _ (labels e G π a)
  by_contra ne
  simp [π,Ne.symm ne] at b

theorem change_outer (n : i ≠ j) (z : bits {i,j} ∈ boundary G (codes e))
    (a : G.eval (alphabet e).table x ≠ 0) (b : x i ∉ Set.range e)
    (p : Equiv.Perm D) (y : B → D) :
    G.eval (alphabet e).table (act p (bits {i,j}) y)=G.eval (alphabet e).table y := by
  let π : D → K := fun d => if d=x i then 1 else 0
  have eq : bits {i,j} * (π ∘ x) = bits {i,j} := by
    funext k
    by_cases h : k ∈ ({i,j} : Finset B)
    · have w : x k=x i := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl
        · rfl
        exact (same e G n z a).symm
      simp [π,w]
    · simp [bits_val,h]
  obtain ⟨t,l⟩ := term_exists G _ a
  obtain ⟨u,k⟩ := (member G _).mp z
  rw [← eq]
  apply symmetry G _ p (u := u*(π ∘ t))
  intro v q
  rw [port_mul,port_map]
  exact outer e _ (k v) b p _ (l v) q

end Holant.Framework.BinaryCode
