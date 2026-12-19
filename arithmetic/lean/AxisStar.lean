import Mathlib
namespace Xinghan.AxisStar
open Finset
set_option maxHeartbeats 1100000

def links (N : ℕ) (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun e => e.1 < e.2 ∧ (e.1*e.2)^2 ≤ N

theorem mem (N : ℕ) (T : Finset ℕ) (a b : ℕ) :
    (a,b) ∈ links N T ↔ (a ∈ T ∧ b ∈ T) ∧ a < b ∧ (a*b)^2 ≤ N := by
  simp [links]

theorem mono {T U : Finset ℕ} (N : ℕ) (h : T ⊆ U) : links N T ⊆ links N U := by
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨ha,hb⟩,g⟩ := (mem N T a b).mp hab
  exact (mem N U a b).mpr ⟨⟨h ha,h hb⟩,g⟩

theorem small {T : Finset ℕ} (N : ℕ) (h : T.card ≤ 2) : (links N T).card ≤ T.card-1 := by
  by_cases g : (links N T).Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := g
    obtain ⟨⟨ha,hb⟩,hlt,_⟩ := (mem N T a b).mp hab
    have n := one_lt_card.mpr ⟨a,ha,b,hb,hlt.ne⟩
    have eq : T = {a,b} :=
      by
        have sub : ({a,b} : Finset ℕ) ⊆ T := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le sub (by rw [card_pair hlt.ne]; exact h)).symm
    have ss : links N T ⊆ {(a,b)} := by
      rintro ⟨x,y⟩ xy
      obtain ⟨⟨hx,hy⟩,l,_⟩ := (mem N T x y).mp xy
      simp only [eq,mem_insert,mem_singleton] at hx hy
      simp only [mem_singleton,Prod.mk.injEq]
      omega
    have e := card_le_card ss
    rw [card_singleton] at e
    omega
  · rw [not_nonempty_iff_eq_empty.mp g,card_empty]
    omega

theorem forbid (N : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 1 ≤ p)
    (hn : T.prod id ≤ N) {p a b c : ℕ} (h : p ∈ T) (ha : a ∈ T)
    (hb : b ∈ T) (hc : c ∈ T) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (p*a)^2 ≤ N ∨ (b*c)^2 ≤ N := by
  have sub : ({p,a,b,c} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have ub := (prod_le_prod_of_subset_of_one_le (f := id) sub (fun i hi _ => hp i hi)).trans hn
  simp [pa,pb,pc,ab,ac,bc] at ub
  have eq : (p*a)*(b*c) ≤ N := by simpa [mul_assoc] using ub
  rcases le_total (p*a) (b*c) with l|l
  · left; rw [sq]; exact (Nat.mul_le_mul_left _ l).trans eq
  · right; rw [sq]; exact (Nat.mul_le_mul_right _ l).trans eq

theorem star (N : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 1 ≤ p)
    (hn : T.prod id ≤ N) (h : T.Nonempty) :
    ∃ G ⊆ links N T, G.card = T.card-3 ∧
       ∀ U : Finset ℕ, (G ∩ links N U).card ≤ U.card-1 := by
  let p := T.min' h
  have ph : p ∈ T := min'_mem T h
  have low : ∀ x ∈ T, p ≤ x := fun x hx => min'_le _ x hx
  let D := (T.erase p).filter fun q => N < (p*q)^2
  have d : D.card ≤ 2 := by
    by_contra! g
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp g
    obtain ⟨ha',a'⟩ := mem_filter.mp ha
    obtain ⟨hb',b'⟩ := mem_filter.mp hb
    obtain ⟨hc',_⟩ := mem_filter.mp hc
    obtain ⟨pa,haT⟩ := mem_erase.mp ha'
    obtain ⟨pb,hbT⟩ := mem_erase.mp hb'
    obtain ⟨pc,hcT⟩ := mem_erase.mp hc'
    have hh := (forbid N T hp hn ph haT hbT hcT pa.symm pb.symm pc.symm ab ac bc).resolve_left a'.not_ge
    have l : p*b ≤ b*c := by simpa [mul_comm] using Nat.mul_le_mul_right b (low c hcT)
    exact b'.not_ge ((Nat.pow_le_pow_left l 2).trans hh)
  have dh : T.card-3 ≤ ((T.erase p) \ D).card := by
    have ds : D ⊆ T.erase p := filter_subset _ _
    rw [card_sdiff_of_subset ds,card_erase_of_mem ph]
    omega
  obtain ⟨R,rs,rc⟩ := exists_subset_card_eq dh
  refine ⟨R.image (fun v => (p,v)),?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨e,ne⟩ := mem_sdiff.mp (rs ha)
    obtain ⟨ap,at'⟩ := mem_erase.mp e
    exact (mem N T p a).mpr ⟨⟨ph,at'⟩,lt_of_le_of_ne (low _ at') ap.symm,
      not_lt.mp fun g => ne (mem_filter.mpr ⟨e,g⟩)⟩
  · rw [card_image_of_injective _ (fun a b he => (Prod.mk.inj he).2),rc]
  · intro U
    by_cases e : p ∈ U
    · have ss : (R.image (fun v => (p,v))) ∩ links N U ⊆
        (U.erase p).image (fun v => (p,v)) := by
        intro z hz
        obtain ⟨hr,hu⟩ := mem_inter.mp hz
        obtain ⟨a,_,rfl⟩ := mem_image.mp hr
        obtain ⟨⟨_,au⟩,lt,_⟩ := (mem N U p a).mp hu
        exact mem_image.mpr ⟨a,mem_erase.mpr ⟨lt.ne',au⟩,rfl⟩
      exact (card_le_card ss).trans (card_image_le.trans (card_erase_of_mem e).le)
    · have emp : (R.image (fun v => (p,v))) ∩ links N U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hr,hu⟩ := mem_inter.mp hz
        obtain ⟨a,_,rfl⟩ := mem_image.mp hr
        exact e ((mem N U p a).mp hu).1.1
      simp [emp]
end Xinghan.AxisStar
