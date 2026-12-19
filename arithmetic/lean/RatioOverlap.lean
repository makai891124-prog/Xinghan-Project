import RatioLine
import UnitCharacters

open Finset
namespace Xinghan.Dilate

theorem small_overlap {n D V K : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hv : 0 < V) (hk : 0 < K) (hn : 2*(V*D) < n)
    (hS : ∀ x ∈ S, x ≤ D ∧ D < 2*x ∧ 0 < f x ∧ f x ≤ D ∧ f x ≠ x)
    (hr : ∀ x ∈ S, ∀ t : ℕ, 0 < t → t < K → x.Coprime t)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x:ZMod n)*f y = (y:ZMod n)*f x) :
    S.card ≤ max ((D/V+1)^2) (D/K+1) := by
  by_contra! ne
  obtain ⟨a,b⟩ := max_lt_iff.mp ne
  have hL := line hv hn a (f:=f) (fun x hx => ⟨(hS x hx).1,(hS x hx).2.2.1,
    (hS x hx).2.2.2.1⟩) h
  let g := fun x : ℕ => x / K
  have hg : Set.MapsTo g (↑S) (↑(range (D/K+1))) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS x hx).1))
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [card_range] : (range (D/K+1)).card < S.card) hg
  have ex : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ g x = g y := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨x,hx,y,hy,l,eq⟩
    · exact ⟨y,hy,x,hx,l,eq.symm⟩
  obtain ⟨x,hx,y,hy,lt,e⟩ := ex
  have cp : x.Coprime y := (Nat.coprime_sub_self_right lt.le).mp
    (hr x hx (y-x) (Nat.sub_pos_of_lt lt) (near hk e.symm))
  have hd : x ∣ f x := cp.dvd_of_dvd_mul_left
    (show x ∣ y * f x by rw [← hL x hx y hy]; exact dvd_mul_right _ _)
  obtain ⟨_,hl,hp,hu,hn⟩ := hS x hx
  obtain ⟨k,e⟩ := hd
  rcases k with _|k
  · simp [e] at hp
  rcases k with _|k
  · exact hn (by simpa using e)
  · have hh : x*2 ≤ f x := by rw [e]; exact Nat.mul_le_mul_left _ (by omega)
    omega

variable {n : ℕ} [NeZero n]

def num (x : G n) : ℕ := (x : ZMod n).val
theorem num_inj : Function.Injective (num (n:=n)) := by
  intro x y e
  exact Units.ext (ZMod.val_injective n e)

def roughBox (S : Finset (G n)) (D K : ℕ) :=
    ∀ x ∈ S, num x ≤ D ∧ D < 2*num x ∧
      ∀ t : ℕ, 0 < t → t < K → (num x).Coprime t

def shift (h : G n) (S : Finset (G n)) := S.image (h * ·)

theorem shift_bound {D V K : ℕ} {S : Finset (G n)}
    (hv : 0 < V) (hk : 0 < K) (hn : 2*(V*D) < n)
    (hS : roughBox S D K) {a b : G n} (hab : a ≠ b) :
    (shift a S ∩ shift b S).card ≤ max ((D/V+1)^2) (D/K+1) := by
  let F := shift a S ∩ shift b S
  let T := F.image (fun z => num (a⁻¹ * z))
  let g := (↑(b⁻¹*a) : ZMod n)
  let f := fun x : ℕ => (g * (x:ZMod n)).val
  have hT (x) (hx : x ∈ T) : ∃ u ∈ S, ∃ v ∈ S, x = num u ∧ f x = num v ∧ u ≠ v := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,ev⟩ := mem_image.mp hb
    rw [inv_mul_cancel_left]
    refine ⟨u,hu,v,hv,rfl,?_,?_⟩
    · have e : b⁻¹*a*u = v := by rw [mul_assoc,← ev,inv_mul_cancel_left]
      unfold f num g
      rw [ZMod.natCast_zmod_val,← Units.val_mul,e]
    · rintro rfl
      exact hab (mul_right_cancel ev.symm)
  have he : T.card = F.card := card_image_of_injective _ (fun _ _ h =>
    mul_left_cancel (num_inj h))
  change F.card ≤ _
  rw [← he]
  refine small_overlap (f:=f) hv hk hn ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,hu,v,hv,hx,hy,ne⟩ := hT x hx
    obtain ⟨h₁,h₂,_⟩ := hS u hu
    obtain ⟨h₃,h₄,_⟩ := hS v hv
    exact ⟨hx ▸ h₁,hx ▸ h₂,by omega,by omega,fun h => ne
      (num_inj (hx.symm.trans (h.symm.trans hy)))⟩
  · intro x hx
    obtain ⟨u,hu,_,_,e,_⟩ := hT x hx
    rw [e]
    exact (hS u hu).2.2
  · intro x _ y _
    unfold f
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    ring

end Xinghan.Dilate
