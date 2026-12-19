import PrimeStep

namespace Xinghan.Peak
open PrimeStep

abbrev Edges := ℕ → ℕ → Prop

/-- Reachability by a finite undirected path from zero. -/
inductive Seen (R : Edges) : ℕ → Prop
  | zero : Seen R 0
  | up {r u : ℕ} (e : R r u) (h : Seen R u) : Seen R r
  | down {r u : ℕ} (e : R r u) (h : Seen R r) : Seen R u

def ConfluentAt (R : Edges) (r : ℕ) : Prop :=
  ∀ u v, R r u → R r v → ∃ k, Relation.ReflTransGen R u k ∧ Relation.ReflTransGen R v k

theorem sink {R : Edges} {u k : ℕ} (h : ∀ i, ¬ R u i)
    (p : Relation.ReflTransGen R u k) : k = u := by
  induction p with
  | refl => rfl
  | tail _ s ih => exact (h _ (ih ▸ s)).elim

theorem fork {R : Edges} (a : R 11 0) (b : R 11 6)
    (h0 : ∀ k, ¬ R 0 k) (h6 : ∀ k, ¬ R 6 k) : ¬ ConfluentAt R 11 := by
  intro h
  obtain ⟨k,f,g⟩ := h 0 6 a b
  have := sink h0 f
  have := sink h6 g
  omega

/-- Retain every actual prime. Omit just the equation 12 = 7 + 5. -/
def Erased (m k : ℕ) := Fall m k ∧ m ≠ 6

theorem missingEdge (k : ℕ) : Fall 6 k ↔ k = 1 := by
  constructor
  · intro h
    obtain ⟨hp,hq,hb⟩ := h.form (by decide)
    have hk : k ≤ 3 := by omega
    interval_cases k <;> norm_num at hp
    rfl
  · rintro rfl
    exact Fall.pair 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem peakZero : Erased 11 0 :=
  ⟨Fall.pair 11 11 (by decide) (by decide) (by decide) (by decide) (by decide),by decide⟩

theorem peakSix : Erased 11 6 :=
  ⟨Fall.pair 17 5 (by decide) (by decide) (by decide) (by decide) (by decide),by decide⟩

theorem erasedNotConfluent : ¬ ConfluentAt Erased 11 := by
  apply fork peakZero peakSix
  · intro k h
    have := h.1.lt
    omega
  · exact fun _ h => h.2 rfl

theorem sixSeen : Seen Erased 6 := .down peakSix (.up peakZero .zero)

theorem oneSeen : Seen Erased 1 := .up ⟨.pin 1 (by decide) (by decide),by decide⟩ .zero

theorem capErased {B n : ℕ} (d : Cap B n) : Seen Erased n := by
  induction d with
  | zero => exact .zero
  | @up m k e _ _ ih =>
    by_cases hm : m = 6
    · exact hm.symm ▸ sixSeen
    · exact .up ⟨e,hm⟩ ih
  | @down m k e _ _ ih =>
    by_cases hm : m = 6
    · subst m
      exact ((missingEdge _).mp e).symm ▸ oneSeen
    · exact .down ⟨e,hm⟩ ih

/-- Pointwise equivalence for the original (infinite) prime graph.
This does not assume or prove either global connectivity assertion. -/
theorem erasedEquivalent (n : ℕ) : Seen Erased n ↔ PrimeReach n := by
  constructor
  · intro h
    apply reach_iff.mpr
    induction h with
    | zero => exact ⟨0,.zero⟩
    | @up m k e _ ih =>
      obtain ⟨B,d⟩ := ih
      exact ⟨max m B,.up e.1 (le_max_left _ _) (d.mono (le_max_right _ _))⟩
    | down e _ ih =>
      obtain ⟨B,d⟩ := ih
      exact ⟨B,.down e.1 d.le d⟩
  · intro h
    obtain ⟨B,c⟩ := reach_iff.mp h
    exact capErased c

def Equation (f : ℕ → ℤ) (p q : ℕ) := f (p+q) + f (p-q) = 2*f p + 2*f q

/-- All solutions with the given boundary data are unchanged by deletion. -/
theorem redundantEquation (f : ℕ → ℤ) (h0 : f 0 = 0)
    (hp : ∀ p : ℕ, Nat.Prime p → f p = (p:ℤ)^2) :
    (∀ p q, Nat.Prime p → Nat.Prime q → q ≤ p → Equation f p q) ↔
    (∀ p q, Nat.Prime p → Nat.Prime q → q ≤ p → (p,q) ≠ (7,5) → Equation f p q) := by
  refine ⟨fun h p q a b c _ => h p q a b c, ?_⟩
  intro h p q a b c
  by_cases e : (p,q) = (7,5)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have h1 := h 11 11 (by decide) (by decide) (by decide) (by decide)
    have h2 := h 17 5 (by decide) (by decide) (by decide) (by decide)
    have a2 := hp 2 (by decide)
    have a5 := hp 5 (by decide)
    have a7 := hp 7 (by decide)
    have a11 := hp 11 (by decide)
    have a17 := hp 17 (by decide)
    norm_num [Equation] at h1 h2 a2 a5 a7 a11 a17 ⊢
    omega
  · exact h p q a b c e

end Xinghan.Peak

namespace Xinghan.Peak
open PrimeStep

def Block (m H : ℕ) : Prop := ∀ q : ℕ, Nat.Prime q → q ≤ H → ¬Nat.Prime (q+2*m)

theorem factorialBlock (m H : ℕ) (hm : 2 < m) (h : H.factorial ∣ m) : Block m H := by
  intro q hq hle hp
  have hd := (Nat.dvd_factorial hq.pos hle).trans h
  have e := hp.eq_one_or_self_of_dvd q (dvd_add (dvd_refl q) (dvd_mul_of_dvd_right hd 2))
  have := hq.two_le
  omega

theorem blockedBudget (m H : ℕ) (hm : 2 < m) (hb : Block m H)
    (hc : Cap (m+H) m) : Split m := by
  by_contra hs
  obtain ⟨q,hq,_,hp,hl,_⟩ := overshoot hc hm hs
  exact hb q hq (by omega) hp

/-- Every permitted upper offset can be removed simultaneously on the
class of factorial multiples, without any connectivity assumption. -/
theorem blockedTest (m H : ℕ) (hm : 2 < m) (hb : Block m H) :
    Test m (m+H) ↔ Split m := by
  constructor
  · intro h
    by_contra hs
    let f (n : ℕ) : ℤ := if n = 2*m then (n:ℤ)^2+1 else (n:ℤ)^2
    have fp (r : ℕ) (hr : Nat.Prime r) : f r = (r:ℤ)^2 := by
      have hodd := hr.eq_two_or_odd
      simp [f,show r ≠ 2*m by omega]
    have prior (k : ℕ) (hk : k < m) : f (2*k) = (2*(k:ℤ))^2 := by
      simp [f,show 2*k ≠ 2*m by omega]
    have edge (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hl : q ≤ p)
        (hlim : p+q ≤ 2*(m+H)) : Equation f p q := by
      have A : p+q ≠ 2*m := fun h => hs ⟨p,q,hp,hq,hl,h⟩
      have D : p-q ≠ 2*m := by
        intro eq
        exact hb q hq (by omega) (by rwa [show q+2*m = p by omega])
      rw [Equation,fp p hp,fp q hq]
      simp only [f,ite_eq_right A,ite_eq_right D,Nat.cast_add,Nat.cast_sub hl]
      ring
    have he := h f fp prior edge
    simp [f] at he
  · intro h f hp hi he
    have h0 := (firstReturn_iff (m := m) (B := m) hm.le le_rfl (by omega)).mpr (Or.inl h)
    exact h0 f hp hi fun p q a b c d => he p q a b c (by omega)

theorem arbitraryWidth (H K : ℕ) :
    ∃ m, K ≤ m ∧ 2 < m ∧ Block m H ∧ (Test m (m+H) ↔ Split m) := by
  let m := (K+3)*H.factorial
  have hK : K+3 ≤ m := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hb := factorialBlock m H (by omega) (dvd_mul_left _ _)
  exact ⟨m,by omega,by omega,hb,blockedTest m H (by omega) hb⟩

end Xinghan.Peak

namespace Xinghan.Peak
open PrimeStep

/-- Odd prime labels with extra residue survivors from 49 upward.
This auxiliary relation is not the prime relation. -/
def Wheel (p : ℕ) :=
  (Nat.Prime p ∧ 3 ≤ p) ∨ (49 ≤ p ∧ p%2 = 1 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0)

def Screen (m k : ℕ) :=
  m ≠ 6 ∧ ((0 < m ∧ m ≤ 2 ∧ k = 0) ∨
    (2 < m ∧ k < m ∧ Wheel (m+k) ∧ Wheel (m-k)))

theorem erasedSubset {m k : ℕ} (h : Erased m k) : Screen m k := by
  refine ⟨h.2,?_⟩
  by_cases hm : 2 < m
  · obtain ⟨hp,hq,hb⟩ := h.1.form hm
    exact Or.inr ⟨hm,h.1.lt,Or.inl ⟨hp,by omega⟩,Or.inl ⟨hq,by omega⟩⟩
  · have hl := h.1.lt
    rcases h.1 with ⟨n,hn,hs⟩ | ⟨p,q,hp,hq,hle,op,oq⟩
    · exact Or.inl ⟨hn,hs,rfl⟩
    · have := hq.two_le
      omega

theorem screenBelow {m k : ℕ} (hl : m+k < 49) : Screen m k ↔ Erased m k := by
  refine ⟨?_,erasedSubset⟩
  rintro ⟨hne,⟨hm,hm',rfl⟩ | ⟨hm,hk,hp,hq⟩⟩
  · exact ⟨.pin m hm hm',hne⟩
  obtain ⟨p,hp3⟩ := hp.resolve_right (fun h => hl.not_ge h.1)
  obtain ⟨q,hq3⟩ := hq.resolve_right (fun h => (by omega : m-k < 49).not_ge h.1)
  refine ⟨?_,hne⟩
  have op := p.eq_two_or_odd.resolve_left (by omega)
  have oq := q.eq_two_or_odd.resolve_left (by omega)
  convert Fall.pair (m+k) (m-k) p q (by omega) op oq using 1 <;> omega

theorem largeWheel {p : ℕ} (hp : 11 ≤ p) (h2 : p%2 = 1)
    (h3 : p%3 ≠ 0) (h5 : p%5 ≠ 0) : Wheel p := by
  by_cases h : 49 ≤ p
  · exact Or.inr ⟨h,h2,h3,h5⟩
  · refine Or.inl ⟨?_,by omega⟩
    have hu : p ≤ 48 := by omega
    interval_cases p <;> norm_num at h2 <;> norm_num at h3 <;> norm_num at h5 <;> norm_num

theorem screenStep (m : ℕ) (hm : 2 < m) (he : m ≠ 6) : ∃ k < m, Screen m k := by
  have step (q : ℕ) (h3 : 3 ≤ q) (hl : q ≤ m) (hq : Nat.Prime q) (hp : Wheel (2*m-q)) :
      ∃ k < m, Screen m k := by
    refine ⟨m-q,by omega,he,Or.inr ⟨hm,by omega,?_,?_⟩⟩
    · rwa [show m+(m-q)=2*m-q by omega]
    · rw [show m-(m-q)=q by omega]
      exact Or.inl ⟨hq,h3⟩
  by_cases h : 15 ≤ m
  · by_cases a : 2*m%3 = 2
    · by_cases b : 2*m%5 = 3
      · by_cases c : 19 ≤ m
        · exact step 19 (by decide) c (by decide)
            (largeWheel (by omega) (by omega) (by omega) (by omega))
        · omega
      · exact step 13 (by decide) (by omega) (by decide)
          (largeWheel (by omega) (by omega) (by omega) (by omega))
    · by_cases b : 2*m%5 = 0
      · exact step 11 (by decide) (by omega) (by decide)
          (largeWheel (by omega) (by omega) (by omega) (by omega))
      · exact step 5 (by decide) (by omega) (by decide)
          (largeWheel (by omega) (by omega) (by omega) (by omega))
  · have hu : m ≤ 14 := by omega
    interval_cases m
    · exact step 3 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 3 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 5 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact (he rfl).elim
    · exact step 3 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 5 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 5 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 3 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 11 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 11 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 13 (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact step 11 (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem allScreen (n : ℕ) : Seen Screen n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 2
    · by_cases hz : n = 0
      · exact hz.symm ▸ Seen.zero
      · exact .up ⟨by omega,Or.inl ⟨by omega,h,rfl⟩⟩ .zero
    by_cases he : n = 6
    · subst n
      exact .down (erasedSubset peakSix) (.up (erasedSubset peakZero) .zero)
    obtain ⟨k,hk,hs⟩ := screenStep n (by omega) he
    exact .up hs (ih k hk)

/-- An actual counterexample for the auxiliary infinite graph only.
All true prime edges survive except 12 = 7+5. -/
theorem screenedCountermodel :
    (∀ n : ℕ, Seen Screen n) ∧ ¬ConfluentAt Screen 11 := by
  refine ⟨allScreen,fork (erasedSubset peakZero) (erasedSubset peakSix) ?_ ?_⟩
  · intro k h
    rcases h.2 with h | h <;> omega
  · exact fun _ h => h.1 rfl

end Xinghan.Peak

namespace Xinghan.Peak
open PrimeStep

/-- A second binary signal. Along actual odd prime edges its only
change occurs when the smaller prime is exactly three. -/
def tone (n : ℕ) : ℕ := (n + if n%3 = 0 then 1 else 0)%2

private theorem notThree {p : ℕ} (hp : p.Prime) (h : 3 < p) : p%3 ≠ 0 := by
  intro e
  have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero e)
  omega

theorem toneChange {m k : ℕ} (hm : 2 < m) (h : Fall m k) :
    tone m ≠ tone k ↔ m = k+3 := by
  obtain ⟨hp,hq,hk⟩ := h.form hm
  by_cases he : m = k+3
  · unfold tone
    split_ifs <;> omega
  have h1 := notThree hp (by omega)
  have h2 := notThree hq (by omega)
  have h3 := hq.eq_two_or_odd.resolve_left (by omega)
  have div : m%3 = 0 ∨ k%3 = 0 := by
    by_contra! h'
    have r := Nat.add_mod m k 3
    have s := Nat.add_mod (m-k) k 3
    rw [Nat.sub_add_cancel (by omega : k ≤ m)] at s
    rcases (show m%3=1 ∨ m%3=2 by omega) with a | a <;>
      rcases (show k%3=1 ∨ k%3=2 by omega) with b | b <;>
      rcases (show (m-k)%3=1 ∨ (m-k)%3=2 by omega) with c | c <;>
      simp only [a,b,c] at r s <;> omega
  unfold tone
  split_ifs <;> omega

theorem crossFork {m u v : ℕ} (hm : 2 < m)
    (hu : Fall m u) (hv : Fall m v) (ht : tone u ≠ tone v) :
    (m = u+3 ∧ m ≠ v+3) ∨ (m = v+3 ∧ m ≠ u+3) := by
  have a := toneChange hm hu
  have b := toneChange hm hv
  have hne : u ≠ v := fun h => ht (congrArg tone h)
  omega

/-- On a sequence of reversible prime edges, switching the two classes
requires odd multiplicity of edges labelled by the prime three. -/
inductive Route : ℕ → ℕ → ℕ → Prop
  | stop (n : ℕ) : Route n n 0
  | next {m k u v t : ℕ} (h : Fall m k) (hm : 2 < m)
      (e : (u = m ∧ v = k) ∨ (u = k ∧ v = m)) {r : ℕ} (d : Route v r t) :
      Route u r (t + if m = k+3 then 1 else 0)

theorem routeParity {u v t : ℕ} (h : Route u v t) :
    tone u ≠ tone v ↔ t%2 = 1 := by
  induction h with
  | stop n => simp
  | @next m k a b t f hm e r d ih =>
    have x := toneChange hm f
    have ltone (n : ℕ) : tone n < 2 := Nat.mod_lt _ (by decide)
    have _ := ltone m
    have _ := ltone k
    have _ := ltone r
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> split_ifs <;> omega

end Xinghan.Peak

