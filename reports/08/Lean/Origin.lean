import Choice

open Fourth
namespace Fifth.Origin

def table (n : ℕ) : Finset Site :=
  (Finset.Icc (0:ℤ) n) ×ˢ (Finset.Icc (0:ℤ) n)

/-- Not bounded by any constant times the number of possible counts for one instruction. -/
def Rich {Y : Type} (F : Site → Y) : Prop :=
  ∀ C : ℕ, ∃ (n : ℕ) (s : Finset Site), s ⊆ table n ∧ Set.InjOn F (s : Set Site) ∧
    C * (n+1) < s.card

theorem rich_of_injective {Y : Type} {F : Site → Y} (h : Function.Injective F) :
    Rich F := by
  intro C
  refine ⟨C,table C,Finset.Subset.refl _,h.injOn,?_⟩
  have he : (Finset.Icc (0:ℤ) C).card = C+1 := by
    rw [Int.card_Icc]; omega
  rw [table,Finset.card_product,he]
  nlinarith

theorem pack {Y : Type} {F : Site → Y} (u : Site) (hu : u ≠ 0)
    (period : ∀ x : Site, F (x+u) = F x)
    (n : ℕ) (s : Finset Site) (hs : s ⊆ table n) (h : Set.InjOn F (s : Set Site)) :
    s.card ≤ (2*(u.1.natAbs + u.2.natAbs)+1)^2 * (n+1) := by
  let r := u.1.natAbs + u.2.natAbs
  let box := Finset.Icc (-(r:ℤ)*n) (((r:ℤ)+1)*n)
  have bounds (x v : ℤ) (hx : x ∈ Finset.Icc (0:ℤ) n) (hv : v.natAbs ≤ r)
      (k : ℕ) (hk : k ∈ Finset.range (n+1)) : x + (k:ℤ)*v ∈ box := by
    rw [Finset.mem_Icc] at hx ⊢
    rw [Finset.mem_range] at hk
    have hl : -(r:ℤ) ≤ v := by omega
    have ht : v ≤ r := by omega
    have hkn : (k:ℤ) ≤ n := by omega
    have a := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg k)
    have b := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg k)
    have c := mul_le_mul_of_nonneg_right hkn (Int.natCast_nonneg r)
    constructor <;> linarith
  have shift (x : Site) (k : ℕ) : F (x+k • u) = F x := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc,period,ih]
  have bound : (s ×ˢ Finset.range (n+1)).card ≤ (box ×ˢ box).card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1 + p.2 • u)
    · rintro ⟨x,k⟩ hh
      obtain ⟨hx,hk⟩ := Finset.mem_product.mp hh
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hs hx)
      apply Finset.mem_product.mpr
      simp only [Prod.fst_add,Prod.snd_add,nsmul_eq_mul]
      exact ⟨bounds _ _ h₁ (by unfold r; omega) _ hk, bounds _ _ h₂ (by unfold r; omega) _ hk⟩
    · rintro ⟨x,k⟩ hx ⟨y,j⟩ hy heq
      change x + k • u = y + j • u at heq
      have ex : x = y := h (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1
        (by rw [← shift x k,heq,shift])
      subst y
      have hh := add_left_cancel heq
      have aux (v : ℤ) (hv : v ≠ 0) (e : k • v = j • v) : k = j := by
        simp only [nsmul_eq_mul] at e
        exact_mod_cast mul_right_cancel₀ hv e
      have ek : k = j := by
        by_cases h1 : u.1 = 0
        · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
          exact aux _ h2 (congrArg Prod.snd hh)
        exact aux _ h1 (congrArg Prod.fst hh)
      rw [ek]
  rw [Finset.card_product,Finset.card_range,Finset.card_product] at bound
  have bc : box.card ≤ (2*r+1)*(n+1) := by
    rw [Int.card_Icc]
    apply Int.toNat_le.mpr
    push_cast
    nlinarith
  apply le_of_mul_le_mul_right _ (Nat.succ_pos n)
  exact bound.trans ((Nat.mul_le_mul bc bc).trans (by unfold r; exact le_of_eq (by rw [Nat.succ_eq_add_one]; ring)))

theorem period_not_rich {Y : Type} {F : Site → Y} (u : Site) (hu : u ≠ 0)
    (period : ∀ x : Site, F (x+u) = F x) : ¬ Rich F := by
  intro hr
  obtain ⟨n,s,hs,h,hc⟩ := hr ((2*(u.1.natAbs + u.2.natAbs)+1)^2)
  exact hc.not_ge (pack u hu period n s hs h)

def answers (q : Site → Bool) (x c : Site) := q (x+c)

theorem shift_answers {q : Site → Bool} {x y : Site} (h : answers q x = answers q y)
    (c : Site) : answers q (x+c) = answers q (y+c) := by
  funext z
  simpa [answers,add_assoc] using congrFun h (c+z)

def post (q : Site → Bool) (P : Site →+ Site) (x : Site) := answers q (P x)

theorem rich_iff {q : Site → Bool} {P : Site →+ Site} :
    Rich (post q P) ↔ Function.Injective (post q P) := by
  refine ⟨fun hr x y h => ?_,rich_of_injective⟩
  by_contra hn
  apply period_not_rich (F := post q P) (x-y) (sub_ne_zero.mpr hn) _ hr
  intro z
  have e := shift_answers (q := q) (x := P x) (y := P y) h (P z - P y)
  unfold post
  rw [map_add,map_sub,show P z + (P x - P y) = P x + (P z - P y) by abel,e]
  congr 1
  abel

def Independent (q : Site → Bool) : Prop := Function.Injective (answers q)

def Respects (q : Site → Bool) (P : Site →+ Site) : Prop :=
  ∀ x y, answers q x = answers q y → post q P x = post q P y

def Recoverable (q : Site → Bool) (P : Site →+ Site) : Prop :=
  ∀ x y, post q P x = post q P y → answers q x = answers q y

theorem separation {q : Site → Bool} {P : Site →+ Site} (h : Respects q P) :
    Rich (post q P) ↔ Independent q ∧ Recoverable q P := by
  rw [rich_iff]
  constructor
  · intro hp
    exact ⟨fun {x y} e => hp (h x y e), fun _ _ e => congrArg (answers q) (hp e)⟩
  · rintro ⟨a,b⟩ x y e
    exact a (b x y e)

def paired (T : Site →+ Site) := (AddMonoidHom.id Site) + T

theorem paired_eq (T : Site →+ Site) (x : Site) : paired T x = x + T x := rfl

theorem signed_criterion (q : Site → Bool) {T : Site →+ Site} (hc : Cross T) :
    Rich (post q (paired T)) ↔ Independent q ∧
    ((∀ x, T x = turn x) ∨ (∀ x, T x = -turn x)) := by
  rw [rich_iff]
  constructor
  · intro hp
    have hin : Function.Injective (fun x => x+T x) :=
      fun {_ _} e => hp (congrArg (answers q) e)
    have ho := (reversible_cross hc).mp hin
    have sq (x : Site) : T (T x) = -x := by
      rcases ho with t | t
      · rw [t,t,twice]
      · rw [t x,map_neg,t,neg_neg,twice]
    have ex (x : Site) : paired T (x - T x) = x+x := by
      rw [paired_eq,map_sub,sq]
      abel
    refine ⟨?_, ho⟩
    intro x y e
    have e2 : answers q (x+x) = answers q (y+y) := by
      exact (shift_answers e x).trans ((congrArg (answers q) (add_comm y x)).trans
        (shift_answers e y))
    have e3 : x - T x = y - T y := by
      apply hp
      unfold post
      rwa [ex, ex]
    have e4 := congrArg (paired T) e3
    rw [ex,ex] at e4
    apply Prod.ext
    · have h' := congrArg Prod.fst e4
      simp only [Prod.fst_add] at h'
      omega
    · have h' := congrArg Prod.snd e4
      simp only [Prod.snd_add] at h'
      omega
  · rintro ⟨a,h⟩ x y e
    exact (reversible_cross hc).mpr h (a e)

/-- Any fixed sample of grid positions can be imitated by a test with a nonzero period. -/
def marker (x : Site) : Bool := decide (x = 0)

theorem marker_independent : Independent marker := by
  intro x y h
  have e := congrFun h (-y)
  apply sub_eq_zero.mp
  simpa [answers,marker,← sub_eq_add_neg] using e

theorem finite_imitation (s : Finset Site) :
    ∃ q : Site → Bool, (∀ x ∈ s, q x = marker x) ∧ ¬ Independent q := by
  let d := s.sup (fun x => x.1.natAbs) + 1
  let q := fun x : Site => decide (x.2 = 0 ∧ (d:ℤ) ∣ x.1)
  have hd : 0 < (d:ℤ) := by unfold d; positivity
  refine ⟨q,?_,?_⟩
  · intro x hx
    have hb : x.1.natAbs < d := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun x : Site => x.1.natAbs) hx)
    have iff0 : (d:ℤ) ∣ x.1 ↔ x.1 = 0 := by
      refine ⟨fun h => ?_, by rintro h; rw [h]; exact dvd_zero _⟩
      by_contra hn
      have l := Int.le_of_dvd (abs_pos.mpr hn) (show (d:ℤ) ∣ |x.1| by rcases le_total 0 x.1 with a|a; rwa [abs_of_nonneg a]; rwa [abs_of_nonpos a, dvd_neg])
      exact (abs_lt.mpr (show -(d:ℤ) < x.1 ∧ x.1 < d by omega)).not_ge l
    simp [q,marker,iff0,Prod.ext_iff,Bool.and_comm]
  · intro h
    have e : answers q ((d:ℤ),0) = answers q 0 := by
      funext c
      simp [answers,q]
    have z := congrArg Prod.fst (h e)
    exact hd.ne' z

def FiniteRich (q : Site → Bool) (P : Site →+ Site) : Prop :=
  ∀ C : ℕ, ∃ (n : ℕ) (s cs : Finset Site), s ⊆ table n ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ c ∈ cs, q (P x+c) ≠ q (P y+c)) ∧
    C * (n+1) < s.card

theorem finitely_testable (q : Site → Bool) (P : Site →+ Site) :
    FiniteRich q P ↔ Rich (post q P) := by
  classical
  constructor
  · intro h C
    obtain ⟨n,s,cs,hs,hc,hn⟩ := h C
    refine ⟨n,s,hs,?_,hn⟩
    intro x hx y hy he
    by_contra hne
    obtain ⟨c,_,hneq⟩ := hc x hx y hy hne
    exact hneq (congrFun he c)
  · intro h C
    obtain ⟨n,s,hs,hc,hn⟩ := h C
    have pick (p : Site × Site) : ∃ c : Site, p.1 ∈ s → p.2 ∈ s → p.1 ≠ p.2 →
        q (P p.1+c) ≠ q (P p.2+c) := by
      by_cases hh : p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2
      · have he : post q P p.1 ≠ post q P p.2 := fun he => hh.2.2 (hc hh.1 hh.2.1 he)
        obtain ⟨c, hne⟩ := Function.ne_iff.mp he
        exact ⟨c,fun _ _ _ => hne⟩
      · exact ⟨0,fun a b d => (hh ⟨a,b,d⟩).elim⟩
    choose c hgood using pick
    refine ⟨n,s,(s ×ˢ s).image c,hs,?_,hn⟩
    intro x hx y hy hne
    exact ⟨c (x,y), Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,
      hgood (x,y) hx hy hne⟩

theorem observable_cross (q : Site → Bool) {T : Site →+ Site} (hc : Cross T) :
    FiniteRich q (paired T) ↔ Independent q ∧
      ((∀ x, T x = turn x) ∨ (∀ x, T x = -turn x)) :=
  (finitely_testable _ _).trans (signed_criterion q hc)

end Fifth.Origin
