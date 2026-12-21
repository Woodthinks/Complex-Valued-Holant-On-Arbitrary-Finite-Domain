import Framework.ProductValue

/-! Exact equality of the full projective table with the amplification of any prescribed finite list of generators. The proof includes every singular word. -/
set_option autoImplicit false
set_option maxHeartbeats 1110000
noncomputable section
namespace Holant.Framework.Paths.Menu
open Matrix Structure

open scoped Kronecker
variable {D : Type} [Fintype D] [DecidableEq D] (G : Menu D)
variable (L : Type) [Fintype L] [DecidableEq L] (b : Bool)

def amp : Matrix D D ℂ →* Matrix (D × L) (D × L) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix L L ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' M N := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul M N (1 : Matrix L L ℂ) (1 : Matrix L L ℂ)

theorem generator (i : Fin G.n) :
    amp L (G.M i) ∈ ordinary (G.extension L b) := by
  refine ⟨singleDiagram (G.extension L b) i.succ pins,?_⟩
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [bend,Matrix.of_apply]
  refine (singleDiagram_eval (G.extension L b) i.succ pins
    (fun c => if c then (y,v) else (x,u))).trans ?_
  change G.M i x y * (if u=v then (1:ℂ) else 0)=G.M i x y * (1:Matrix L L ℂ) u v
  rw [Matrix.one_apply]

theorem carried (M) (h : M ∈ G.words) : amp L M ∈ ordinary (G.extension L b) := by
  let S := (ordinaryMonoid (G.extension L b)).comap (amp L)
  have s : Reversible S := by
    intro A m
    have e : amp L Aᵀ=(amp L A)ᵀ := by
      ext ⟨i,u⟩ ⟨j,v⟩
      change A j i*(1:Matrix L L ℂ) u v=A j i*(1:Matrix L L ℂ) v u
      simp only [one_apply,eq_comm (a := u)]
    change amp L Aᵀ ∈ ordinary _
    rw [e]
    exact ordinary_transpose m
  exact G.into s (G.generator L b) h

theorem product_table [Nonempty L] :
    binary (G.extension L b)=(directions G.words).map (amp L) := by
  ext M
  rw [mem_binary,Submonoid.mem_map]
  constructor
  · rintro ⟨T,c,rfl⟩
    obtain ⟨A,m,w,e⟩ := (G.first T).binary G.rev
    obtain ⟨z,k⟩ := G.second T
    refine ⟨(c*(w*z)) • A,⟨A,m,_,rfl⟩,?_⟩
    ext ⟨i,u⟩ ⟨j,v⟩
    change ((c*(w*z)) • A) i j * (1:Matrix L L ℂ) u v=c*bend T (i,u) (j,v)
    rw [bend,Matrix.of_apply,G.values,e,Matrix.smul_apply,smul_eq_mul]
    have y : (Prod.snd ∘ (fun a : Bool => if a then (j,v) else (i,u)))=
        (fun a : Bool => if a then v else u) := by funext a;cases a <;> rfl
    rw [y,k]
    change _=c*(w*A i j*(z*(1:Matrix L L ℂ) u v))
    ring
  rintro ⟨_,⟨A,m,c,rfl⟩,rfl⟩
  obtain ⟨T,t⟩ := G.carried L b A m
  exact ⟨T,c,by rw [t];exact Matrix.smul_kronecker _ _ _⟩

end Holant.Framework.Paths.Menu
