import Narrow
namespace Xinghan.SharpBand
open Finset

theorem one_low {δ e h t i p f : ℝ} (_hd : 0 ≤ δ) (hd' : δ ≤ 29/200)
    (he : e = 1-δ/2) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ h)
    (hi : -(29/100)*t ≤ i) (hi' : i ≤ (29/100)*h)
    (hp : -(69/80)*t ≤ p) (hp' : p ≤ -t/2)
    (hf : f = e-2*h+δ*h+2*t+i+p) : |f| ≤ e := by
  rw [abs_le]
  constructor <;> nlinarith

theorem crossed {δ e h t p f : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 29/200)
    (he : e = 1-δ/2) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ h)
    (hp : -(69/80)*t ≤ p) (hp' : p ≤ -t/2)
    (hf : f = e-2*h+δ*h+2*t+p) : |f| ≤ e :=
  one_low hd hd' he hh hh' ht ht' (i:=0) (by linarith) (by linarith)
    hp hp' (by linarith)

theorem two_low_piece {r h g b : ℝ} (hr : h ≤ min r 1) (h0 : 0 ≤ h)
    (hg : |g| ≤ 29/200*h) (hb : |b| ≤ 29/400*h) :
    -69/80 ≤ g - 3*b - min r 1 / 2 ∧ g - 3*b - min r 1 / 2 ≤ 0 := by
  rw [abs_le] at hg hb
  constructor <;> linarith [min_le_right r (1:ℝ)]

theorem two_low {u v e : ℝ} (he : 371/400 ≤ e)
    (hu : -69/80 ≤ u ∧ u ≤ 0) (hv : -69/80 ≤ v ∧ v ≤ 0) :
    |e+u+v| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

theorem no_low {e x y z u v w : ℝ} (he : 371/400 ≤ e) (hh : x+y+z ≤ 1)
    (hu : -(29/100)*(x+y) ≤ u ∧ u ≤ 0)
    (hv : -(29/100)*(x+z) ≤ v ∧ v ≤ 0)
    (hw : -(29/100)*(y+z) ≤ w ∧ w ≤ 0) : |u+v+w| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

theorem sharp_count {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (h : ∀ i ∈ s, |f i| ≤ (1/(6*a))*(1/(1+k/a)))
    (lower : 2 ≤ ∑ i ∈ s, f i ^ 2) : 72*(a+k)^2 ≤ s.card := by
  have aux := Narrow.rows_needed s f (by positivity) h lower
  have h0 : 0 < a+k := by positivity
  have id : 72*(a+k)^2 = 2/((1/(6*a))*(1/(1+k/a)))^2 := by
    field_simp
    ring
  exact id.le.trans aux

end Xinghan.SharpBand

