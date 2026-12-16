import Holant.FiniteProducts

/-! An explicit polynomial grid for word substitution. In each of a fixed
number of power blocks all exponents from zero up to the histogram bound
suffice. The right-hand table may be rectangular and singular. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open Matrix

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def grid {W : Type} [Monoid W] (N : ℕ) :
    (l : List W) → (Fin l.length → Fin (N+1)) → W
  | [], _ => 1
  | a :: l, e => a ^ (e 0).val * grid N l (Fin.tail e)

theorem grid_cons {W : Type} [Monoid W] {N : ℕ} (a : W) (l : List W)
    (i : Fin (N+1)) (e : Fin l.length → Fin (N+1)) :
    grid N (a::l) (Fin.cons i e) = a ^ i.val * grid N l e := by
  simp [grid]

theorem grid_mem {W : Type} [Monoid W] (N : ℕ) (l : List W) (e : Fin l.length → Fin (N+1)) :
    grid N l e ∈ products l := by
  induction l with
  | nil => exact Set.mem_singleton _
  | cons a l ih => exact ⟨_,_,ih (Fin.tail e),rfl⟩

def width (D E : Type) [Fintype D] [Fintype E] (n : ℕ) := (n+1)^Fintype.card (D × E)

def unaryStep (E : Type) [DecidableEq E] (A : Matrix D D ℂ) (_ : Unit) :
    D × E → D × E → ℂ := liftLeft E A

theorem unary_run (A : Matrix D D ℂ) (B : Matrix D E ℂ) (x : List Unit) :
    run (unaryStep E A) (tab B) x = tab (A^x.length * B) := by
  induction x with
  | nil => simp [run]
  | cons _ w ih =>
    change (liftLeft E A *ᵥ run (unaryStep E A) (tab B) w) = _
    rw [ih,left_action,List.length_cons,pow_succ',Matrix.mul_assoc]

theorem single_grid (A : Matrix D D ℂ) (B : Matrix D E ℂ) (n k : ℕ) :
    power n (tab (A^k * B)) ∈ layer
      (Set.range (fun i : Fin (width D E n + 1) => tab (A^i.val * B))) n := by
  obtain ⟨s,_,hl,he⟩ := word_basis (unaryStep E A) (tab B) n
  have h : power n (tab (A^k * B)) ∈ layer (Set.range (run (unaryStep E A) (tab B))) n := by
    apply Submodule.subset_span
    apply Set.mem_image_of_mem
    exact ⟨List.replicate k (),by rw [unary_run,List.length_replicate]⟩
  rw [← he] at h
  refine (Submodule.span_mono (Set.image_mono ?_)) h
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨⟨w.length,Nat.lt_succ_of_le (hl w hw)⟩,(unary_run A B w).symm⟩

theorem grid_span (n : ℕ) (l : List (Matrix D D ℂ)) (B : Matrix D E ℂ)
    (C : Matrix D D ℂ) (hc : C ∈ products l) :
    power n (tab (C * B)) ∈
      layer (Set.range fun e => tab (grid (width D E n) l e * B)) n := by
  induction l generalizing C with
  | nil =>
    obtain rfl := Set.mem_singleton_iff.mp hc
    exact Submodule.subset_span (Set.mem_image_of_mem _
      (show tab (1 * B) ∈ Set.range _ from ⟨fun i : Fin 0 => i.elim0,rfl⟩))
  | cons A l ih =>
    obtain ⟨k,C,hc,rfl⟩ := hc
    let N := width D E n
    let V := layer (Set.range fun e => tab (grid N (A :: l) e * B)) n
    let L := liftPower n (liftLeft E (A^k))
    have act (Y : Matrix D E ℂ) : L (power n (tab Y)) = power n (tab (A^k * Y)) := by
      change tensor n (liftLeft E (A^k)) *ᵥ power n (tab Y) = _
      rw [tensor_action,left_action]
    have hs : layer (Set.range fun e => tab (grid N l e * B)) n ≤ V.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨e,rfl⟩,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,act]
      have h := single_grid A (grid N l e * B) n k
      refine (Submodule.span_mono (Set.image_mono ?_)) h
      rintro _ ⟨i,rfl⟩
      exact ⟨Fin.cons i e,by simp only [grid_cons,Matrix.mul_assoc]⟩
    rw [Matrix.mul_assoc,← act]
    exact hs (ih C hc)

theorem grid_expansion (l : List (Matrix D D ℂ)) (B : Matrix D E ℂ) {X : Matrix D E ℂ}
    (hx : tab X ∈ cone (Set.range fun a : ↥(products l) => tab (a.val * B))) (n : ℕ) :
    ∃ c : (Fin l.length → Fin (width D E n + 1)) → ℂ,
      ∑ e, c e • power n (tab (grid (width D E n) l e * B)) = power n (tab X) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  have hl : layer (Set.range fun a : ↥(products l) => tab (a.val * B)) n ≤
      layer (Set.range fun e => tab (grid (width D E n) l e * B)) n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact grid_span n l B a a.property
  rw [show (fun e => power n (tab (grid (width D E n) l e * B))) =
      power n ∘ (fun e => tab (grid (width D E n) l e * B)) from rfl,Set.range_comp]
  exact hl (power_mem_layer hx n)

/-- The monoid, the right-hand input and all exponents are kept distinct.
In particular the list of bases is independent of the oracle instance. -/
theorem fixed_grid (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    {S : Set (Matrix D D ℂ)} (hs : Over K S) (hu : ∀ x ∈ S, IsUnit x) :
    ∃ l : List (Matrix D D ℂ), (∀ x ∈ l, x ∈ Submonoid.closure S) ∧
      ∀ X : Matrix D D ℂ, tab X ∈ cone (tab '' S) →
      ∀ (B : Matrix D E ℂ) (n : ℕ),
        ∃ c : (Fin l.length → Fin (width D E n + 1)) → ℂ,
          ∑ e, c e • power n (tab (grid (width D E n) l e * B)) = power n (tab (X * B)) := by
  obtain ⟨l,hl,h⟩ := matrix_blocks K hs hu
  refine ⟨l,hl,fun X hx B n => grid_expansion l B ?_ n⟩
  apply right_cone B _ (h hx)
  rintro C ⟨x,hx',he⟩
  exact subset_cone _ ⟨⟨x,hx'⟩,congrArg (fun Y => tab (Y * B)) (tab_inj he)⟩

end Holant.Interpolation
