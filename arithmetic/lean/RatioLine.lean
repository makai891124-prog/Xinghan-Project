import Mathlib
open Finset
namespace Xinghan.Dilate

theorem lift_small {n x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (x : ZMod n) = (y : ZMod n)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val h

theorem near {x y V : ℕ} (hv : 0 < V) (he : x / V = y / V) : x - y < V := by
  have hx := Nat.mod_add_div x V
  have hy := Nat.mod_add_div y V
  rw [he] at hx
  have := Nat.mod_lt x hv
  omega

theorem smaller_ratio {n D V x y u v a b : ℕ}
    (hN : 2*(V*D) < n) (hD : a ≤ D) (hu : b ≤ D) (hb : 0 < b)
    (hx : x < y) (hd : y-x ≤ V) (he : u-v ≤ V) (he' : v-u ≤ V)
    (hm : (y:ZMod n)*b = (a:ZMod n)*v) (hm' : (x:ZMod n)*b = (a:ZMod n)*u) :
    (y-x)*b = (v-u)*a := by
  have h₀ : (y-x)*b ≤ V*D := Nat.mul_le_mul hd hu
  have h₁ : 0 < (y-x)*b := by have := Nat.sub_pos_of_lt hx; positivity
  have hh : ((y-x:ℕ):ZMod n)*b = (v:ZMod n)*a - (u:ZMod n)*a := by
    rw [Nat.cast_sub hx.le,sub_mul,hm,hm',mul_comm (a:ZMod n),mul_comm (a:ZMod n)]
  rcases le_total u v with l|l
  · refine lift_small (n:=n) (by omega) (by have := Nat.mul_le_mul he' hD; omega) ?_
    rw [Nat.cast_mul,Nat.cast_mul,hh,Nat.cast_sub l,sub_mul]
  · have hh' : (((y-x)*b+(u-v)*a : ℕ) : ZMod n) = ((0:ℕ):ZMod n) := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hh,Nat.cast_sub l,sub_mul,Nat.cast_zero]
      ring
    have := lift_small (n:=n) (by have := Nat.mul_le_mul he hD; omega) (by omega) hh'
    omega

/-- Even when D exceeds the square root, a sufficiently populous
modular line inside a dyadic box lifts to a genuine rational line. -/
theorem line {n D V : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} (hv : 0 < V)
    (hn : 2*(V*D) < n) (hsize : (D/V+1)^2 < S.card)
    (hS : ∀ x ∈ S, x ≤ D ∧ 0 < f x ∧ f x ≤ D)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x:ZMod n)*f y = (y:ZMod n)*f x) :
    ∀ x ∈ S, ∀ y ∈ S, x*f y = y*f x := by
  let g := fun x => (x/V, f x/V)
  let U := range (D/V+1)
  have hg : Set.MapsTo g (↑S) (↑(U ×ˢ U)) := by
    intro x hx
    obtain ⟨a,_,b⟩ := hS x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right a)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right b))⟩
  have hsize' : (U ×ˢ U).card < S.card := by simpa [U,sq] using hsize
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hsize' hg
  have ex : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ g x = g y := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨x,hx,y,hy,l,eq⟩
    · exact ⟨y,hy,x,hx,l,eq.symm⟩
  obtain ⟨x,hx,y,hy,lt,e⟩ := ex
  have e₁ : x/V = y/V := congrArg Prod.fst e
  have e₂ : f x/V = f y/V := congrArg Prod.snd e
  have hi (a) (ha : a ∈ S) : (y-x)*f a = (f y-f x)*a :=
    smaller_ratio hn (hS a ha).1 (hS a ha).2.2 (hS a ha).2.1 lt
      (near hv e₁.symm).le (near hv e₂).le (near hv e₂.symm).le (h y hy a ha) (h x hx a ha)
  intro a ha b hb
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt)
  calc
    _ = a*((y-x)*f b) := by ring
    _ = b*((y-x)*f a) := by rw [hi b hb,hi a ha];ring
    _ = _ := by ring

end Xinghan.Dilate
