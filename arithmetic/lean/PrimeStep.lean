import HardBridge

namespace Xinghan.PrimeStep

/-- Split the even value represented by a vertex. -/
def Split (m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧ p+q = 2*m

/-- Orient odd prime edges toward the smaller endpoint. Pin the two
nonzero roots to zero to express agreement of all three boundary values. -/
inductive Fall : ℕ → ℕ → Prop
  | pin (n : ℕ) (hn : 0 < n) (hs : n ≤ 2) : Fall n 0
  | pair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : q ≤ p)
      (op : p % 2 = 1) (oq : q % 2 = 1) : Fall ((p+q)/2) ((p-q)/2)

theorem Fall.lt {m k : ℕ} (h : Fall m k) : k < m := by
  cases h with
  | pin => assumption
  | pair p q hp hq => have := hq.two_le; omega

theorem Fall.form {m k : ℕ} (h : Fall m k) (hm : 2 < m) :
    (m+k).Prime ∧ (m-k).Prime ∧ k+3 ≤ m := by
  cases h with
  | pin => omega
  | pair p q hp hq =>
    have := hq.two_le
    rw [show (p+q)/2 + (p-q)/2 = p by omega, show (p+q)/2 - (p-q)/2 = q by omega]
    exact ⟨hp, hq, by omega⟩

theorem split_iff {m : ℕ} (hm : 2 < m) : Split m ↔ ∃ k, Fall m k := by
  constructor
  · rintro ⟨p,q,hp,hq,hle,he⟩
    have := hq.two_le
    have op := hp.eq_two_or_odd.resolve_left (by omega)
    have oq := hq.eq_two_or_odd.resolve_left (by omega)
    exact ⟨(p-q)/2, (show (p+q)/2 = m by omega) ▸ Fall.pair p q hp hq hle op oq⟩
  · rintro ⟨k,hk⟩
    obtain ⟨hp,hq,hl⟩ := hk.form hm
    exact ⟨m+k,m-k,hp,hq,by omega,by omega⟩

/-- Descending derivations. -/
inductive Drain : ℕ → ℕ → Prop
  | stop (m : ℕ) : Drain m m
  | cons {m k n : ℕ} (h : Fall m k) (d : Drain k n) : Drain m n

def Ground (m : ℕ) : Prop := Drain m 0

/-- Undirected connectivity in the induced interval from 0 through B. -/
inductive Cap (B : ℕ) : ℕ → Prop
  | zero : Cap B 0
  | up {m k : ℕ} (h : Fall m k) (hb : m ≤ B) (d : Cap B k) : Cap B m
  | down {m k : ℕ} (h : Fall m k) (hb : m ≤ B) (d : Cap B m) : Cap B k

theorem Cap.le {B n : ℕ} (h : Cap B n) : n ≤ B := by
  cases h with
  | zero => omega
  | up => assumption
  | down h k => exact h.lt.le.trans k

theorem Cap.mono {B n C : ℕ} (h : Cap B n) (hb : B ≤ C) : Cap C n := by
  induction h with
  | zero => exact .zero
  | up f b _ ih => exact .up f (b.trans hb) ih
  | down f b _ ih => exact .down f (b.trans hb) ih

theorem Cap.ambient {B n : ℕ} (h : Cap B n) : PrimeReach n := by
  induction h with
  | zero => exact .root 0 (by decide)
  | up f _ _ ih =>
    cases f with
    | pin => exact .root _ (by omega)
    | pair p q hp hq hl op oq => exact .up p q hp hq hl op oq ih
  | down f _ _ ih =>
    cases f with
    | pin => exact .root 0 (by decide)
    | pair p q hp hq hl op oq => exact .down p q hp hq hl op oq ih

theorem reach_iff {n : ℕ} : PrimeReach n ↔ ∃ B, Cap B n := by
  refine ⟨fun h => ?_, fun ⟨_,d⟩ => d.ambient⟩
  induction h with
  | root k hk =>
    by_cases hz : k = 0
    · exact ⟨k,hz.symm ▸ Cap.zero⟩
    · exact ⟨k,.up (.pin k (by omega) hk) le_rfl .zero⟩
  | up p q hp hq hl op oq _ ih =>
    obtain ⟨B,h⟩ := ih
    exact ⟨max B ((p+q)/2),.up (.pair p q hp hq hl op oq) (le_max_right _ _) (h.mono (le_max_left _ _))⟩
  | down p q hp hq hl op oq _ ih =>
    obtain ⟨B,h⟩ := ih
    exact ⟨B,.down (.pair p q hp hq hl op oq) h.le h⟩

theorem Drain.backward {m n B : ℕ} (h : Drain m n) (hb : m ≤ B) (hn : Cap B n) :
    Cap B m := by
  induction h with
  | stop => assumption
  | cons f _ ih => exact .up f hb (ih (f.lt.le.trans hb) hn)

theorem Drain.forward {m n B : ℕ} (h : Drain m n) (hm : Cap B m) : Cap B n := by
  induction h with
  | stop => assumption
  | cons f _ ih => exact ih (.down f hm.le hm)

theorem Ground.cap {m B : ℕ} (h : Ground m) (hb : m ≤ B) : Cap B m :=
  Drain.backward h hb .zero

theorem Ground.split {m : ℕ} (h : Ground m) (hm : 2 < m) : Split m := by
  rw [split_iff hm]
  cases h with
  | stop => omega
  | cons f => exact ⟨_,f⟩

theorem baseGround {m : ℕ} (h : m ≤ 2) : Ground m := by
  by_cases hz : m = 0
  · exact hz.symm ▸ Drain.stop 0
  · exact .cons (.pin m (by omega) h) (.stop 0)

theorem goldbach_iff_ground : BinaryGoldbach ↔ ∀ m, Ground m := by
  constructor
  · intro h m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hs : m ≤ 2
      · exact baseGround hs
      obtain ⟨k,hk⟩ := (split_iff (by omega : 2 < m)).mp (h m (by omega))
      exact .cons hk (ih k hk.lt)
  · intro h m hm
    rcases hm.eq_or_lt with he | hl
    · exact ⟨2,2,Nat.prime_two,Nat.prime_two,le_rfl,by omega⟩
    · exact (h m).split hl

/-- If there is no descending edge, access must go through an odd
prime difference 2m with a larger endpoint, using at least m+3. -/
theorem overshoot {B m : ℕ} (h : Cap B m) (hm : 2 < m) (hs : ¬Split m) :
    ∃ q, q.Prime ∧ 3 ≤ q ∧ (q+2*m).Prime ∧ m+q ≤ B ∧ Cap B (m+q) := by
  cases h with
  | zero => omega
  | up f => exact (hs ((split_iff hm).mpr ⟨_,f⟩)).elim
  | @down n _ f hb d =>
    have := f.lt
    obtain ⟨hp,hq,ht⟩ := f.form (by omega)
    refine ⟨n-m,hq,by omega,?_,by omega,?_⟩
    · rwa [show n-m+2*m = n+m by omega]
    · rwa [show m+(n-m) = n by omega]

theorem budget_iff : BinaryGoldbach ↔ ∀ m, Cap (m+2) m := by
  refine ⟨fun h m => ((goldbach_iff_ground.mp h) m).cap (by omega), ?_⟩
  intro h m hm
  rcases hm.eq_or_lt with he | hl
  · exact ⟨2,2,Nat.prime_two,Nat.prime_two,le_rfl,by omega⟩
  by_contra hn
  obtain ⟨q,_,hq,_,hb,_⟩ := overshoot (h m) hl hn
  omega

/-- At a mixed peak the same even sum yields two distinct branches.
Exactly one has a strictly descending derivation to the boundary. -/
def Mixed (r : ℕ) : Prop :=
  ∃ u v, Fall r u ∧ Fall r v ∧ Ground u ∧ ¬ Ground v

def JoinAt (r : ℕ) : Prop :=
  ∀ u v, Fall r u → Fall r v → ∃ k, Drain u k ∧ Drain v k

theorem branchGround {r v : ℕ} (h : ¬Mixed r) (hr : Ground r) (f : Fall r v) :
    Ground v := by
  cases hr with
  | stop => have := f.lt; omega
  | @cons _ u _ g d =>
    by_contra hv
    exact h ⟨u,v,g,f,d,hv⟩

theorem capGround {B n : ℕ} (h : Cap B n) (pure : ∀ r ≤ B, ¬Mixed r) : Ground n := by
  induction h with
  | zero => exact .stop 0
  | up f _ _ ih => exact .cons f ih
  | down f b _ ih => exact branchGround (pure _ b) ih f

theorem Drain.preserve {m n r : ℕ} (d : Drain m n) (h : Ground m)
    (hm : m < r) (pure : ∀ j < r, ¬Mixed j) : Ground n := by
  induction d with
  | stop => assumption
  | cons f _ ih => exact ih (branchGround (pure _ hm) h f) (f.lt.trans hm)

theorem Drain.append {m n k : ℕ} (d : Drain m n) (e : Drain n k) : Drain m k := by
  induction d with
  | stop => assumption
  | cons f _ ih => exact .cons f (ih e)

theorem firstConflict {r : ℕ} (h : Mixed r) (pure : ∀ j < r, ¬Mixed j) :
    ¬JoinAt r := by
  intro hj
  obtain ⟨u,v,fu,fv,hu,hv⟩ := h
  obtain ⟨k,du,dv⟩ := hj u v fu fv
  exact hv (dv.append (du.preserve hu fu.lt pure))

theorem stuck {n : ℕ} (h : ¬ Ground n) :
    ∃ k, Drain n k ∧ 2 < k ∧ ¬ Split k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : 2 < n := lt_of_not_ge (mt baseGround h)
    by_cases hs : Split n
    · obtain ⟨u,f⟩ := (split_iff hn).mp hs
      obtain ⟨k,d,hk,he⟩ := ih u f.lt (fun hu => h (.cons f hu))
      exact ⟨k,.cons f d,hk,he⟩
    · exact ⟨n,.stop n,hn,hs⟩

/-- The first budget exposing any unsplit vertex equals the first
mixed peak. This statement is finite at each B and does not assume
that the unsplit vertex itself is adjacent to that peak. -/
theorem leak_iff (B : ℕ) :
    (∃ m, Cap B m ∧ 2 < m ∧ ¬ Split m) ↔ ∃ r ≤ B, Mixed r := by
  constructor
  · rintro ⟨m,h,hm,hs⟩
    by_contra! pure
    exact hs ((capGround h pure).split hm)
  · rintro ⟨r,hr,u,v,fu,fv,hu,hv⟩
    obtain ⟨k,d,hk,he⟩ := stuck hv
    have cv : Cap B v := .down fv hr (.up fu hr (hu.cap (fu.lt.le.trans hr)))
    exact ⟨k,d.forward cv,hk,he⟩

/-- Budget form of the frozen bridge after eliminating the function variable. -/
theorem bridge_budget :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∀ n, ∃ B, Cap B n) → ∀ n, Cap (n+2) n) := by
  simp only [bridge_residual, ← reach_iff, ← budget_iff]

/-- Local confluence is sufficient and necessary under global reachability. -/
theorem confluence_iff (h : ∀ n, PrimeReach n) :
    BinaryGoldbach ↔ ∀ r, JoinAt r := by
  classical
  constructor
  · intro hg r u v _ _
    exact ⟨0,goldbach_iff_ground.mp hg u,goldbach_iff_ground.mp hg v⟩
  · intro hj
    have no : ¬ ∃ r, Mixed r := by
      intro hs
      exact firstConflict (Nat.find_spec hs) (fun _ k => Nat.find_min hs k) (hj _)
    apply goldbach_iff_ground.mpr
    intro n
    obtain ⟨B,d⟩ := reach_iff.mp (h n)
    exact capGround d (fun j _ t => no ⟨j,t⟩)

theorem bridge_confluence :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∀ n, PrimeReach n) → ∀ r, JoinAt r) := by
  rw [bridge_residual]
  exact ⟨fun f h => (confluence_iff h).mp (f h), fun f h => (confluence_iff h).mpr (f h)⟩

/-- The original equation observed only on prime sums at most 2B.
All values strictly below the test vertex are pinned, as in the task. -/
def Test (m B : ℕ) : Prop :=
  ∀ f : ℕ → ℤ,
    (∀ r : ℕ, r.Prime → f r = (r : ℤ)^2) →
    (∀ k : ℕ, k < m → f (2*k) = (2*(k : ℤ))^2) →
    (∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → p+q ≤ 2*B →
      f (p+q) + f (p-q) = 2*f p + 2*f q) →
    f (2*m) = (2*(m : ℤ))^2

/-- The first possible back-propagation. The larger sum 2m+6 must
have a second representation with smaller half-difference. -/
def FirstReturn (m : ℕ) : Prop :=
  (2*m+3).Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧ p+q = 2*m+6 ∧ 3 < q

private theorem evenComposite {r : ℕ} (hr : r.Prime) (hl : 2 < r) (he : r % 2 = 0) :
    False := by
  rcases hr.eq_two_or_odd with h|h <;> omega

/-- Exact sharp boundary for local observations on the original primes.
At budgets m,m+1,m+2 only a direct split suffices. At m+3 a second,
explicitly testable mechanism enters. No assumption of Goldbach is used. -/
theorem firstReturn_iff {m B : ℕ} (hm : 2 ≤ m) (hl : m ≤ B) (hu : B ≤ m+3) :
    Test m B ↔ Split m ∨ (m+3 ≤ B ∧ FirstReturn m) := by
  classical
  constructor
  · intro h
    by_contra hn
    have noSplit : ¬Split m := fun s => hn (.inl s)
    let e := fun n : ℕ => if n = 2*m then (1:ℤ)
      else if n = 2*m+6 ∧ (2*m+3).Prime then -1 else 0
    let f := fun n : ℕ => (n : ℤ)^2 + e n
    have fp (r : ℕ) (hr : r.Prime) : f r = (r : ℤ)^2 := by
      have h1 : r ≠ 2*m := fun eq => evenComposite hr (by omega) (by omega)
      have h2 : r ≠ 2*m+6 := fun eq => evenComposite hr (by omega) (by omega)
      simp [f,e,h1,h2]
    have prior (k : ℕ) (hk : k < m) : f (2*k) = (2*(k : ℤ))^2 := by
      simp [f,e,show 2*k ≠ 2*m by omega,show 2*k ≠ 2*m+6 by omega]
    have edge (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
        (hb : p+q ≤ 2*B) : f (p+q) + f (p-q) = 2*f p + 2*f q := by
      have q2 := hq.two_le
      have A : p+q ≠ 2*m := fun eq => noSplit ⟨p,q,hp,hq,hle,eq⟩
      have D : p-q ≠ 2*m+6 := by omega
      have iff : p-q = 2*m ↔ p+q = 2*m+6 ∧ (2*m+3).Prime := by
        constructor
        · intro hd
          have hn2 : q ≠ 2 := fun eq => evenComposite hp (by omega) (by omega)
          exact ⟨by omega, (show p = 2*m+3 by omega) ▸ hp⟩
        · rintro ⟨hs,hp3⟩
          have hn2 : q ≠ 2 := fun eq => evenComposite hp (by omega) (by omega)
          have hn3 : ¬ 3 < q := fun hq3 =>
            hn (.inr ⟨by omega,hp3,p,q,hp,hq,hle,hs,hq3⟩)
          omega
      have err : e (p+q) + e (p-q) = 0 := by
        simp only [e,ite_eq_right A,iff,D,false_and,ite_false]
        split_ifs <;> norm_num
      rw [fp p hp,fp q hq]
      dsimp only [f]
      rw [Nat.cast_add,Nat.cast_sub hle]
      linear_combination err
    have bad := h f fp prior edge
    simp [f,e] at bad
  · intro h f fp prior edge
    have inferSum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
        (hb : p+q ≤ 2*B) (hd : p-q < 2*m) (he : (p-q) % 2 = 0) :
        f (p+q) = (↑(p+q : ℕ) : ℤ)^2 := by
      have fk := prior ((p-q)/2) (by omega)
      have eq : f (p-q) = (↑(p-q : ℕ) : ℤ)^2 := by
        rw [← show 2*((p-q)/2) = p-q by omega]
        simpa using fk
      have h1 := edge p q hp hq hle hb
      rw [eq,fp p hp,fp q hq,Nat.cast_sub hle] at h1
      rw [Nat.cast_add]
      linear_combination h1
    rcases h with ⟨p,q,hp,hq,hle,hs⟩ | ⟨hb,hp3,p,q,hp,hq,hle,hs,hq3⟩
    · have := hq.two_le
      have h1 := inferSum p q hp hq hle (by omega) (by omega) (by omega)
      rw [hs] at h1
      simpa using h1
    · have h1 := inferSum p q hp hq hle (by omega) (by omega) (by omega)
      rw [hs] at h1
      have h2 := edge (2*m+3) 3 hp3 (by decide) (by omega) (by omega)
      rw [show 2*m+3+3 = 2*m+6 by omega,show 2*m+3-3 = 2*m by omega,
        h1,fp _ hp3,fp 3 (by decide)] at h2
      push_cast at h2
      linear_combination h2

theorem direct_iff {m : ℕ} (hm : 2 ≤ m) : Test m (m+2) ↔ Split m := by
  rw [firstReturn_iff hm (by omega) (by omega)]
  simp

theorem exactTruncation : BinaryGoldbach ↔ ∀ m, 2 ≤ m → Test m (m+2) := by
  exact ⟨fun h m hm => (direct_iff hm).mpr (h m hm),fun h m hm => (direct_iff hm).mp (h m hm)⟩

private theorem nonzeroMod {p r : ℕ} (hp : p.Prime) (hr : 1 < r) (hlt : r < p) :
    p % r ≠ 0 := by
  intro h
  have := hp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h)
  omega

/-- The first possible return has restricted residues for both
primes in its second representation. -/
theorem firstReturnResidue {m : ℕ} (hm : 2 ≤ m) (hf : FirstReturn m) :
    m % 3 ≠ 0 ∧ m % 5 ≠ 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧
      p+q = 2*m+6 ∧ 3 < q ∧ p % 3 = m % 3 ∧ q % 3 = m % 3 := by
  obtain ⟨ha,p,q,hp,hq,hl,hs,hq3⟩ := hf
  have a := nonzeroMod ha (by decide : 1 < 3) (by omega)
  have b := nonzeroMod ha (by decide : 1 < 5) (by omega)
  have c := nonzeroMod hp (by decide : 1 < 3) (by omega)
  have d := nonzeroMod hq (by decide : 1 < 3) hq3
  refine ⟨by omega,by omega,p,q,hp,hq,hl,hs,hq3,?_⟩
  have z : m % 3 ≠ 0 := by omega
  have r : (p+q)%3 = (2*m+6)%3 := by rw [hs]
  rw [Nat.add_mod p q 3,Nat.add_mod (2*m) 6 3,Nat.mul_mod 2 m 3] at r
  rcases (show m%3=1 ∨ m%3=2 by omega) with em|em <;>
    rcases (show p%3=1 ∨ p%3=2 by omega) with ep|ep <;>
    rcases (show q%3=1 ∨ q%3=2 by omega) with eq|eq <;>
    norm_num [em,ep,eq] at r <;> norm_num [em,ep,eq]

/-- Two CRT classes exclude both upward offsets 3 and 5. -/
theorem jointBarrier {m B : ℕ} (hm : 2 < m) (hs : ¬ Split m) (h : Cap B m)
    (hr : m % 15 = 0 ∨ m % 15 = 11) : m + 7 ≤ B := by
  obtain ⟨q,hq,h3,hp,hB,_⟩ := overshoot h hm hs
  have a := nonzeroMod hp (by decide : 1 < 3) (by omega)
  have b := nonzeroMod hp (by decide : 1 < 5) (by omega)
  have c := hq.eq_two_or_odd.resolve_left (by omega)
  by_contra! hn
  have r3 : m%3 = m%15%3 := (Nat.mod_mod_of_dvd m (by decide : 3 ∣ 15)).symm
  have r5 : m%5 = m%15%5 := (Nat.mod_mod_of_dvd m (by decide : 5 ∣ 15)).symm
  rw [Nat.add_mod,Nat.mul_mod 2 m,r3] at a
  rw [Nat.add_mod,Nat.mul_mod 2 m,r5] at b
  rcases (show q=3 ∨ q=5 by omega) with eq|eq <;> rcases hr with hr|hr <;>
    norm_num [eq,hr] at a <;> norm_num [eq,hr] at b

/- A finite control experiment deleting only prime 7. It tests the
logic of a proposed proof, without asserting a Goldbach exception. -/
namespace Control

def Visible (p : ℕ) : Prop := p.Prime ∧ p ≠ 7

def DataAt (B : ℕ) (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ (∀ p, Visible p → f p = (p:ℤ)^2) ∧
    ∀ p q, Visible p → Visible q → q ≤ p → p+q ≤ 2*B →
      f (p+q) + f (p-q) = 2*f p + 2*f q

theorem noTwelve : ¬ ∃ p q, Visible p ∧ Visible q ∧ q ≤ p ∧ p+q = 12 := by
  rintro ⟨p,q,hp,hq,hl,he⟩
  have h1 : q ≤ 6 := by omega
  rw [show p = 12-q by omega] at hp
  unfold Visible at hp hq
  interval_cases q <;> norm_num at hp
  norm_num at hq

theorem everyPrefix {B : ℕ} (hB : 11 ≤ B) (f : ℕ → ℤ) (h : DataAt B f) :
    ∀ m ≤ 11, f (2*m) = (2*(m:ℤ))^2 := by
  obtain ⟨h0,hp,he⟩ := h
  have step (p q : ℕ) (a : Visible p) (b : Visible q) (hl : q ≤ p) (hk : p+q ≤ 22) :
      f (p+q) + f (p-q) = 2*(p:ℤ)^2 + 2*(q:ℤ)^2 := by
    rw [he p q a b hl (by omega),hp p a,hp q b]
  have p2 : Visible 2 := by norm_num [Visible]
  have p3 : Visible 3 := by norm_num [Visible]
  have p5 : Visible 5 := by norm_num [Visible]
  have p11 : Visible 11 := by norm_num [Visible]
  have p13 : Visible 13 := by norm_num [Visible]
  have p17 : Visible 17 := by norm_num [Visible]
  have h1 := hp 2 p2
  have h2 := step 2 2 p2 p2 (by decide) (by decide)
  have h3 := step 3 3 p3 p3 (by decide) (by decide)
  have h4 := step 5 3 p5 p3 (by decide) (by decide)
  have h5 := step 5 5 p5 p5 (by decide) (by decide)
  have h6 := step 17 5 p17 p5 (by decide) (by decide)
  have h7 := step 11 3 p11 p3 (by decide) (by decide)
  have h8 := step 11 5 p11 p5 (by decide) (by decide)
  have h9 := step 13 5 p13 p5 (by decide) (by decide)
  have h10 := step 17 3 p17 p3 (by decide) (by decide)
  have h11 := step 11 11 p11 p11 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  intro m hm
  interval_cases m <;> norm_num <;> omega

/-- A hidden input at 12 is invisible through 20, then the two
decompositions 22 = 17+5 = 11+11 force it via 12 = 17-5. -/
theorem exactThreshold (B : ℕ) :
    (∀ f, DataAt B f → f 12 = 144) ↔ 11 ≤ B := by
  constructor
  · intro h
    by_contra! hb
    let f := fun n : ℕ => if n = 12 then (145 : ℤ) else (n:ℤ)^2
    have fp (p : ℕ) (hp : Visible p) : f p = (p:ℤ)^2 := by
      have hn : p ≠ 12 := by rintro rfl; norm_num [Visible] at hp
      simp [f,hn]
    have d : DataAt B f := by
      refine ⟨by norm_num [f],fp,?_⟩
      intro p q hp hq hl hs
      have hn : p+q ≠ 12 := fun e => noTwelve ⟨p,q,hp,hq,hl,e⟩
      have hd : p-q ≠ 12 := by
        intro e
        have h1 : q ≤ 4 := by omega
        rw [show p = 12+q by omega] at hp
        unfold Visible at hp hq
        interval_cases q <;> norm_num at hp
        norm_num at hq
      rw [fp p hp,fp q hq]
      simp only [f,ite_eq_right hn,ite_eq_right hd,Nat.cast_add,Nat.cast_sub hl]
      ring
    have hh := h f d
    norm_num [f] at hh
  · intro hb f d
    simpa using everyPrefix hb f d 6 (by decide)

end Control
end Xinghan.PrimeStep
