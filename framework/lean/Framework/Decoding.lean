import Framework.Arithmetic

/-! An exact two-coordinate decoder over an arbitrary real coefficient
subfield. The trace tag can be used with each nonempty connected component. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Realification

def coeffs (l : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let p := coeffs l n
    (p.1 - (l : ℤ)*p.2, p.1 + p.2)

theorem coords {β : ℝ} {l : ℕ} (hb : β^2 = (l : ℝ)) (n : ℕ) :
    (alpha β ^ n).re = ((coeffs l n).1 : ℝ) ∧
    (alpha β ^ n).im = β * ((coeffs l n).2 : ℝ) := by
  induction n with
  | zero => simp [coeffs]
  | succ n ih =>
    simp only [pow_succ,Complex.mul_re,Complex.mul_im,ih.1,ih.2,coeffs,
      show (alpha β).re=1 from rfl,show (alpha β).im=β from rfl]
    push_cast
    rw [← hb]
    constructor <;> ring

theorem components_ne {β : ℝ} {l : ℕ} (h : 3 < l) (hb : β^2 = (l : ℝ))
    {n : ℕ} (hn : 0 < n) : ((coeffs l n).1 : ℝ) ≠ 0 ∧ ((coeffs l n).2 : ℝ) ≠ 0 := by
  have p := tag_nonzero h hb hn
  rw [(coords hb n).1,(coords hb n).2] at p
  exact ⟨p.1,right_ne_zero_of_mul p.2⟩

theorem coordinates_unique (K : Subfield ℝ) {β x y u v : ℝ} (hout : β ∉ K)
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (he : x + β*y = u + β*v) : x=u ∧ y=v := by
  by_cases eq : y = v
  · rw [eq] at he
    exact ⟨add_right_cancel he,eq⟩
  exfalso
  apply hout
  have hb : β = (u-x)/(y-v) := by
    apply (eq_div_iff (sub_ne_zero.mpr eq)).mpr
    linarith
  rw [hb]
  exact K.div_mem (K.sub_mem hu hx) (K.sub_mem hy hv)

def readTag (β : ℝ) (n : ℕ) (z : ℂ) : ℝ := 2 * (alpha β ^ n * z).re

theorem readTag_eq {β : ℝ} {l : ℕ} (hb : β^2 = (l : ℝ)) (n : ℕ) (z : ℂ) :
    readTag β n z = 2 * ((coeffs l n).1 : ℝ) * z.re +
      β * (-2 * ((coeffs l n).2 : ℝ) * z.im) := by
  rw [readTag,Complex.mul_re,(coords hb n).1,(coords hb n).2]
  ring

def recover (l n : ℕ) (x y : ℝ) : ℂ :=
  ⟨x / (2 * ((coeffs l n).1 : ℝ)), y / (-2 * ((coeffs l n).2 : ℝ))⟩

theorem readTag_inverse (K : Subfield ℝ) {β : ℝ} {l n : ℕ} (h : 3 < l)
    (hb : β^2 = (l : ℝ)) (hout : β ∉ K) (hn : 0 < n) {z : ℂ}
    (hz : z.re ∈ K) (hz' : z.im ∈ K) {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (he : x + β*y = readTag β n z) : recover l n x y = z := by
  have two : (2:ℝ) ∈ K := by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  rw [readTag_eq hb] at he
  obtain ⟨ex,ey⟩ := coordinates_unique K hout hx hy
    (K.mul_mem (K.mul_mem two (K.intCast_mem _)) hz)
    (K.mul_mem (K.mul_mem (K.neg_mem two) (K.intCast_mem _)) hz') he
  obtain ⟨a,b⟩ := components_ne h hb hn
  rw [ex,ey]
  apply Complex.ext
  · exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero a)
  · exact mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) b)

def Over (K : Subfield ℝ) (z : ℂ) := z.re ∈ K ∧ z.im ∈ K

theorem readTag_injective (K : Subfield ℝ) {β : ℝ} {l n : ℕ}
    (h : 3 < l) (hb : β^2 = (l : ℝ)) (hout : β ∉ K) (hn : 0 < n) :
    Set.InjOn (readTag β n) {z | Over K z} := by
  intro z hz w hw e
  have two : (2:ℝ) ∈ K := by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  have hx := K.mul_mem (K.mul_mem two (K.intCast_mem (coeffs l n).1)) hz.1
  have hy := K.mul_mem (K.mul_mem (K.neg_mem two) (K.intCast_mem (coeffs l n).2)) hz.2
  have q := (readTag_eq hb n z).symm
  exact (readTag_inverse K h hb hout hn hz.1 hz.2 hx hy q).symm.trans
    (readTag_inverse K h hb hout hn hw.1 hw.2 hx hy (q.trans e))

end Holant.Framework.Realification
