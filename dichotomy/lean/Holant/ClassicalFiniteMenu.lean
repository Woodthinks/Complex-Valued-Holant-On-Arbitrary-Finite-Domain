import Holant.ClassicalFiniteProjective

/-!
# Closure of algebraic menus

Products and sums over bounded index sets remain in uniform finite menus.
These constructions are used for tensor products and for reconstruction
from line expectations.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm.Menu

open scoped Classical
open Finset

def mul (A B : Menu) : Menu where
  values := Set.image2 (· * ·) A.values B.values
  finite := A.finite.image2 _ B.finite
  algebraic := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (A.algebraic x hx).mul (B.algebraic y hy)

def div (A B : Menu) : Menu where
  values := Set.image2 (· / ·) A.values B.values
  finite := A.finite.image2 _ B.finite
  algebraic := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change IsAlgebraic ℚ (x / y)
    rw [div_eq_mul_inv]
    exact (A.algebraic x hx).mul (B.algebraic y hy).inv

def conjugate (A : Menu) : Menu where
  values := star '' A.values
  finite := A.finite.image _
  algebraic := by
    rintro _ ⟨x,hx,rfl⟩
    exact IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (A.algebraic _ hx)

def sums (A : Menu) (n : ℕ) : Menu where
  values := ⋃ k ∈ Set.Iic n, Set.range fun u : Fin k → A.values => ∑ i, (u i).val
  finite := by
    let _ := A.finite.fintype
    exact (Set.finite_Iic n).biUnion fun _ _ => Set.finite_range _
  algebraic := by
    intro z hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,f,rfl⟩ := Set.mem_iUnion.mp hk
    exact sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      (fun i _ => A.algebraic _ (f i).property)

def products (A : Menu) (n : ℕ) : Menu where
  values := ⋃ k ∈ Set.Iic n, Set.range fun u : Fin k → A.values => ∏ i, (u i).val
  finite := by
    let _ := A.finite.fintype
    exact (Set.finite_Iic n).biUnion fun _ _ => Set.finite_range _
  algebraic := by
    intro z hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,f,rfl⟩ := Set.mem_iUnion.mp hk
    exact prod_induction _ _ (fun _ _ => IsAlgebraic.mul) isAlgebraic_one
      (fun i _ => A.algebraic _ (f i).property)

def ranks (n : ℕ) : Menu where
  values := (fun x : ℕ => (x : ℂ)) '' Set.Iic n
  finite := (Set.finite_Iic n).image _
  algebraic := by
    rintro _ ⟨x,_,rfl⟩
    exact isAlgebraic_natCast _

def phases (n : ℕ) (hn : 0 < n) : Menu where
  values := insert 0 (↑(Polynomial.nthRootsFinset n (1 : ℂ)) : Set ℂ)
  finite := (Finset.finite_toSet _).insert _
  algebraic := by
    rintro z (rfl|hz)
    · exact isAlgebraic_zero
    apply IsAlgebraic.of_pow hn
    rw [(Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mp hz]
    exact isAlgebraic_one

variable {I : Type} [Fintype I] {A : Menu} {n : ℕ}

theorem sum {u : I → ℂ} (h : ∀ i, u i ∈ A.values) (hc : Fintype.card I ≤ n) :
    ∑ i, u i ∈ (A.sums n).values := by
  let e := (Fintype.equivFin I).symm
  exact Set.mem_iUnion.mpr ⟨Fintype.card I,Set.mem_iUnion.mpr
    ⟨hc,⟨fun i => ⟨u (e i),h _⟩,e.sum_comp u⟩⟩⟩

theorem prod {u : I → ℂ} (h : ∀ i, u i ∈ A.values) (hc : Fintype.card I ≤ n) :
    ∏ i, u i ∈ (A.products n).values := by
  let e := (Fintype.equivFin I).symm
  exact Set.mem_iUnion.mpr ⟨Fintype.card I,Set.mem_iUnion.mpr
    ⟨hc,⟨fun i => ⟨u (e i),h _⟩,e.prod_comp u⟩⟩⟩

end FiniteForm.Menu

end Holant.Pauli

