import Peak
import Joint

namespace Xinghan.PeakDescent
open PrimeStep Finset

/-- Arithmetic form of an actual odd-prime edge, with no pins. -/
def Ray (a b : ℕ) : Prop := b+3 ≤ a ∧ (a+b).Prime ∧ (a-b).Prime

theorem ray_iff {a b : ℕ} (ha : 2 < a) : Ray a b ↔ Fall a b := by
  constructor
  · rintro ⟨h,hp,hq⟩
    have op := hp.eq_two_or_odd.resolve_left (by omega)
    have oq := hq.eq_two_or_odd.resolve_left (by omega)
    convert Fall.pair (a+b) (a-b) hp hq (by omega) op oq using 1 <;> omega
  · intro f
    obtain ⟨hp,hq,h⟩ := f.form ha
    exact ⟨h,hp,hq⟩

/-- A cut in the strict sublevel graph. This predicate is entirely finite. -/
structure Cut (r : ℕ) (S : Finset ℕ) : Prop where
  inside : ∀ x ∈ S, 2 < x ∧ x < r
  closed : ∀ a < r, ∀ b, Ray a b → (a ∈ S ↔ b ∈ S)

/-- Consecutive decompositions of the level 2r distinguished by the cut. -/
structure Cross (r : ℕ) (S : Finset ℕ) (u v : ℕ) : Prop where
  left : Ray r u
  right : Ray r v
  order : u < v
  adjacent : ∀ t, u < t → t < v → ¬Ray r t
  colors : ¬(u ∈ S ↔ v ∈ S)

def Breach (r : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (u v : ℕ), Cut r S ∧ Cross r S u v

theorem consecutive {r u v : ℕ} {S : Finset ℕ}
    (hu : Ray r u) (hv : Ray r v) (hd : ¬(u ∈ S ↔ v ∈ S)) :
    ∃ a b, Cross r S a b := by
  classical
  let Good (d : ℕ) := ∃ a b, Ray r a ∧ Ray r b ∧ a < b ∧ ¬(a ∈ S ↔ b ∈ S) ∧ b-a = d
  have hx : ∃ d, Good d := by
    rcases lt_trichotomy u v with h|h|h
    · exact ⟨_,u,v,hu,hv,h,hd,rfl⟩
    · exact (hd (by rw [h])).elim
    · exact ⟨_,v,u,hv,hu,h,fun e => hd e.symm,rfl⟩
  obtain ⟨a,b,ha,hb,hab,hd',he⟩ := Nat.find_spec hx
  refine ⟨a,b,ha,hb,hab,?_,hd'⟩
  intro t hat htb ht
  by_cases h : a ∈ S ↔ t ∈ S
  · exact Nat.find_min hx (show b-t < Nat.find hx by omega)
      ⟨t,b,ht,hb,htb,fun e => hd' (h.trans e),rfl⟩
  · exact Nat.find_min hx (show t-a < Nat.find hx by omega) ⟨a,t,ha,ht,hat,h,rfl⟩

theorem first_breach {r : ℕ} (h : Mixed r) (prior : ∀ j < r, ¬ Mixed j) :
    Breach r := by
  classical
  let S := (range r).filter fun x => ¬Ground x
  have mem (x : ℕ) : x ∈ S ↔ x < r ∧ ¬Ground x := by simp [S]
  have cut : Cut r S := by
    constructor
    · intro x hx
      obtain ⟨hl,hg⟩ := (mem x).mp hx
      exact ⟨lt_of_not_ge (mt baseGround hg),hl⟩
    · intro j hj k e
      have f := (ray_iff (show 2 < j from by have := e.1; omega)).mp e
      rw [mem,mem,and_iff_right hj,and_iff_right (f.lt.trans hj)]
      exact not_congr ⟨fun hg => branchGround (prior j hj) hg f, fun hg => .cons f hg⟩
  obtain ⟨u,v,fu,fv,gu,gv⟩ := h
  have hr : 2 < r := by
    have : 2 < v := lt_of_not_ge (mt baseGround gv)
    exact this.trans fv.lt
  obtain ⟨a,b,hab⟩ := consecutive ((ray_iff hr).mpr fu) ((ray_iff hr).mpr fv)
    (S:=S) (fun h => ((mem u).mp (h.mpr ((mem v).mpr ⟨fv.lt,gv⟩))).2 gu)
  exact ⟨S,a,b,cut,hab⟩

theorem Cut.lower {r m x k : ℕ} {S : Finset ℕ} (c : Cut r S)
    (min : ∀ y ∈ S, m ≤ y) (hx : x ∈ S) (e : Fall x k) : m ≤ k := by
  obtain ⟨hg,hl⟩ := c.inside x hx
  exact min k ((c.closed x hl k ((ray_iff hg).mpr e)).mp hx)

theorem Cut.unsplit {r m : ℕ} {S : Finset ℕ} (c : Cut r S)
    (hm : m ∈ S) (min : ∀ y ∈ S, m ≤ y) : ¬Split m := by
  intro h
  obtain ⟨k,f⟩ := (split_iff (c.inside m hm).1).mp h
  exact f.lt.not_ge (c.lower min hm f)

theorem Breach.unsplit {r : ℕ} (h : Breach r) : ∃ m < r, 2 < m ∧ ¬Split m := by
  obtain ⟨S,u,v,c,a⟩ := h
  have hn : S.Nonempty := by
    by_contra! e
    exact a.colors (by simp [e])
  obtain ⟨h₁,h₂⟩ := c.inside _ (min'_mem S hn)
  exact ⟨_,h₂,h₁,c.unsplit (min'_mem S hn) (min'_le _)⟩

/-- Under the hypothesis in the hard task, it suffices to test arithmetic
cuts at *consecutive* pairs, without quantifying over infinite paths. -/
theorem cut_criterion (h : ∀ n, PrimeReach n) :
    BinaryGoldbach ↔ ∀ r, ¬Breach r := by
  classical
  constructor
  · intro bg r hr
    obtain ⟨m,_,hm,hs⟩ := hr.unsplit
    exact hs (bg m hm.le)
  · intro hc
    have no : ¬∃ r, Mixed r := by
      intro e
      exact hc _ (first_breach (Nat.find_spec e) (fun _ k => Nat.find_min e k))
    apply goldbach_iff_ground.mpr
    intro n
    obtain ⟨B,d⟩ := reach_iff.mp (h n)
    exact capGround d (fun j _ t => no ⟨j,t⟩)

theorem bridge_cuts :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ ((∀ n, PrimeReach n) → ∀ r, ¬Breach r) := by
  rw [bridge_residual]
  exact ⟨fun f h => (cut_criterion h).mp (f h), fun f h => (cut_criterion h).mpr (f h)⟩

/-- Any split of a cut vertex near its floor is extremely unbalanced. -/
theorem Cut.small_summand {r m x p q : ℕ} {S : Finset ℕ} (c : Cut r S)
    (min : ∀ y ∈ S, m ≤ y) (hx : x ∈ S)
    (hp : p.Prime) (hq : q.Prime) (hl : q ≤ p) (hs : p+q = 2*x) : q ≤ x-m := by
  have hg := (c.inside x hx).1
  have op := hp.eq_two_or_odd.resolve_left (by have := hq.two_le; omega)
  have oq := hq.eq_two_or_odd.resolve_left (by omega)
  have f : Fall x ((p-q)/2) := by
    convert Fall.pair p q hp hq hl op oq using 1
    omega
  have := c.lower min hx f
  omega

theorem Cut.no_pair {r m x j : ℕ} {S : Finset ℕ} (c : Cut r S)
    (min : ∀ y ∈ S, m ≤ y) (hx : x ∈ S) (hj : 3 ≤ j) (w : j*(x-m)<2*x) :
    ∀ p ∈ windows (2*x) j, ¬(2*x-p).Prime := by
  apply (noPair_short x j (c.inside x hx).1 hj).mpr
  intro k f
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (c.lower min hx f) x)) w

theorem Cut.shift {r m q : ℕ} {S : Finset ℕ} (c : Cut r S)
    (hm : m ∈ S) (hq : q.Prime) (hg : 3 ≤ q)
    (hp : (2*m+q).Prime) (hl : m+q < r) : m+q ∈ S := by
  have e : Ray (m+q) m := by
    refine ⟨by omega, ?_, ?_⟩
    · rwa [show m+q+m = 2*m+q by omega]
    · rwa [show m+q-m = q by omega]
  exact (c.closed _ hl _ e).mpr hm

def offsets (r m : ℕ) : Finset ℕ :=
  (range (r-m)).filter fun q => 3 ≤ q ∧ q < 2*m ∧ q.Prime ∧ (2*m+q).Prime

def emptyCenters (r m : ℕ) : Finset ℕ :=
  (range r).filter fun x => m ≤ x ∧ x < 3*m ∧
    ∀ p ∈ windows (2*x) 3, ¬(2*x-p).Prime

/-- A cut does not just force the floor to fail. Every prime-difference
shift in the first two widths produces an additional empty central window. -/
theorem Cut.many_empty {r m : ℕ} {S : Finset ℕ} (c : Cut r S)
    (hm : m ∈ S) (min : ∀ y ∈ S, m ≤ y) :
    1 + (offsets r m).card ≤ (emptyCenters r m).card := by
  have mg := c.inside m hm
  have h : insert 0 (offsets r m) ⊆ (range (r-m)) := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact mem_range.mpr (by omega)
    · exact (mem_filter.mp hq).1
  have sub : (insert 0 (offsets r m)).image (m+·) ⊆ emptyCenters r m := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have hq' := mem_range.mp (h hq)
    have aux : m+q ∈ S ∧ q < 2*m := by
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨by simpa,by omega⟩
      obtain ⟨_,hg,hq',hp,hp'⟩ := mem_filter.mp hq
      exact ⟨c.shift hm hp hg hp' (by omega),hq'⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,
      c.no_pair min aux.1 le_rfl (by omega)⟩
  have e := card_le_card sub
  have h0 : 0 ∉ offsets r m := by simp [offsets]
  rw [card_image_of_injective _ (show Function.Injective (m+·) from fun _ _ he => Nat.add_left_cancel he),
    card_insert_of_notMem h0] at e
  omega

theorem Cut.shift_even {r m q : ℕ} {S : Finset ℕ} (c : Cut r S)
    (hm : m ∈ S) (min : ∀ y ∈ S, m ≤ y) (odd : m%2=1) (hq : q ∈ offsets r m) :
    4 ∣ 2*(m+q) ∧ ∀ p ∈ windows (2*(m+q)) 3, ¬(2*(m+q)-p).Prime := by
  obtain ⟨h,hg,hu,hq,hp⟩ := mem_filter.mp hq
  have hl := mem_range.mp h
  have := hq.eq_two_or_odd
  exact ⟨by omega,c.no_pair min (c.shift hm hq hg hp (by omega)) le_rfl (by omega)⟩

def Linked (x y : ℕ) : Prop := Ray x y ∨ Ray y x

theorem Cut.link {r x y : ℕ} {S : Finset ℕ} (c : Cut r S)
    (hx : x < r) (hy : y < r) (e : Linked x y) : x ∈ S ↔ y ∈ S := by
  rcases e with e|e
  · exact c.closed _ hx _ e
  · exact (c.closed _ hy _ e).symm

theorem Cross.no_neighbor {r u v : ℕ} {S : Finset ℕ} (h : Cross r S u v)
    (c : Cut r S) {t : ℕ} (ht : t < r) : ¬(Linked u t ∧ Linked v t) := by
  have hu := h.left.1
  have hv := h.right.1
  exact fun e => h.colors ((c.link (by omega) ht e.1).trans (c.link (by omega) ht e.2).symm)

/-- A common translation down of all four primes would give a common
neighbor strictly below the offending peak. -/
theorem Cross.no_translate {r u v : ℕ} {S : Finset ℕ} (h : Cross r S u v)
    (c : Cut r S) {d : ℕ} (hd : 0 < d) (hl : v+d+3 ≤ r) :
    ¬ ((r+u-d).Prime ∧ (r-u-d).Prime ∧ (r+v-d).Prime ∧ (r-v-d).Prime) := by
  rintro ⟨a,b,f,g⟩
  have h1 := h.order
  apply h.no_neighbor c (t:=r-d) (by omega)
  rw [show r+u-d = r-d+u by omega] at a
  rw [show r-u-d = r-d-u by omega] at b
  rw [show r+v-d = r-d+v by omega] at f
  rw [show r-v-d = r-d-v by omega] at g
  exact ⟨Or.inr ⟨by omega,a,b⟩,Or.inr ⟨by omega,f,g⟩⟩

private theorem mod_three {n : ℕ} (h : n.Prime) (g : 3 < n) : n%3 ≠ 0 := by
  intro e
  have := h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero e)
  omega

private theorem divisible {r u : ℕ} (h : Ray r u) (hu : u+3 < r) (hr : r%3 ≠ 0) :
    u%3 = 0 := by
  have a := mod_three h.2.1 (by omega)
  have b := mod_three h.2.2 (by omega)
  have e : r-u+u = r := by omega
  rw [Nat.add_mod] at a
  have f := congrArg (·%3) e
  rw [Nat.add_mod] at f
  rcases (show r%3=1 ∨ r%3=2 by omega) with i|i <;>
    rcases (show (r-u)%3=1 ∨ (r-u)%3=2 by omega) with j|j <;>
    rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with k|k|k <;>
      norm_num [i,k] at a <;> norm_num [i,j,k] at f <;> exact k

theorem Cross.gap {r u v : ℕ} {S : Finset ℕ} (h : Cross r S u v) :
    2 ∣ v-u ∧ (r%3 = 0 ∨ v+3 = r ∨ 6 ∣ v-u) := by
  have hv := h.right.1
  have hl := h.order
  have a := h.left.2.1.eq_two_or_odd.resolve_left (by omega)
  have b := h.right.2.1.eq_two_or_odd.resolve_left (by omega)
  have : 2 ∣ v-u := by omega
  refine ⟨this,?_⟩
  by_cases g : r%3 = 0
  · exact Or.inl g
  by_cases q : v+3 = r
  · exact Or.inr (Or.inl q)
  have h₁ := divisible h.left (by omega) g
  have h₂ := divisible h.right (by omega) g
  exact Or.inr (Or.inr ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd this (by omega)))

def Terminal (x : ℕ) : Prop := ∀ y, ¬Fall x y

def Collision (r : ℕ) : Prop :=
  ∃ m n, Terminal m ∧ Terminal n ∧ m ≠ n ∧ Drain r m ∧ Drain r n

theorem terminal_path (x : ℕ) : ∃ y, Drain x y ∧ Terminal y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : ∃ k, Fall x k
    · obtain ⟨k,e⟩ := h
      obtain ⟨y,d,t⟩ := ih k e.lt
      exact ⟨y,.cons e d,t⟩
    · exact ⟨x,.stop x,fun _ e => h ⟨_,e⟩⟩

theorem drains_le {x y : ℕ} (d : Drain x y) : y ≤ x := by
  induction d with
  | stop => exact le_rfl
  | cons e _ ih => exact ih.trans e.lt.le

theorem Cut.follow {r x y : ℕ} {S : Finset ℕ} (c : Cut r S)
    (h : x < r) (d : Drain x y) : x ∈ S ↔ y ∈ S := by
  induction d with
  | stop => exact Iff.rfl
  | @cons x k _ e _ ih =>
    refine Iff.trans ?_ (ih (e.lt.trans h))
    by_cases hx : 2 < x
    · exact c.closed x h k ((ray_iff hx).mpr e)
    · have he := e.lt
      exact ⟨fun a => (hx (c.inside x a).1).elim,
        fun a => (hx ((c.inside k a).1.trans he)).elim⟩

theorem Breach.collision {r : ℕ} (h : Breach r) : Collision r := by
  obtain ⟨S,u,v,c,e⟩ := h
  have hu := e.left.1
  have hv := e.right.1
  obtain ⟨x,dx,tx⟩ := terminal_path u
  obtain ⟨y,dy,ty⟩ := terminal_path v
  refine ⟨x,y,tx,ty,?_,.cons ((ray_iff (by omega)).mp e.left) dx,
    .cons ((ray_iff (by omega)).mp e.right) dy⟩
  rintro rfl
  exact e.colors ((c.follow (by omega) dx).trans (c.follow (by omega) dy).symm)

private theorem unfolds {r m n : ℕ} (d : Drain r m) (f : Drain r n)
    (tn : Terminal m) (hne : m ≠ n) : ∃ u, Fall r u ∧ Drain u m := by
  cases d with
  | stop =>
    cases f with
    | stop => exact (hne rfl).elim
    | cons e => exact (tn _ e).elim
  | cons e d => exact ⟨_,e,d⟩

private theorem larger_sink {r : ℕ} (h : Collision r) :
    ∃ m n, Terminal m ∧ Terminal n ∧ n < m ∧ Drain r m ∧ Drain r n := by
  obtain ⟨m,n,tm,tn,he,d,f⟩ := h
  rcases lt_or_gt_of_ne he with a|a
  · exact ⟨n,m,tn,tm,a,f,d⟩
  · exact ⟨m,n,tm,tn,a,d,f⟩

/-- At the earliest collision, choose the entire basin of the larger
sink. Every vertex of the cut reduces to its minimum by a directed path. -/
theorem first_collision {r : ℕ} (h : Collision r)
    (prior : ∀ j < r, ¬Collision j) :
    ∃ (S : Finset ℕ) (u v m : ℕ), Cut r S ∧ Cross r S u v ∧
      m ∈ S ∧ Terminal m ∧ ∀ z, z ∈ S ↔ z < r ∧ Drain z m := by
  classical
  obtain ⟨m,n,tm,tn,hlt,d,f⟩ := larger_sink h
  obtain ⟨a,fa,da⟩ := unfolds d f tm hlt.ne'
  obtain ⟨b,fb,db⟩ := unfolds f d tn hlt.ne
  have hm : 2 < m := lt_of_not_ge (fun hm => tm _ (.pin m (by omega) hm))
  have hmr : m < r := lt_of_le_of_lt (drains_le da) fa.lt
  let S := (range r).filter fun z => Drain z m
  have mem (z : ℕ) : z ∈ S ↔ z < r ∧ Drain z m := by simp [S]
  have cut : Cut r S := by
    constructor
    · intro z hz
      obtain ⟨hl,hg⟩ := (mem z).mp hz
      exact ⟨lt_of_lt_of_le hm (drains_le hg),hl⟩
    · intro j hj k e
      have fj := (ray_iff (show 2 < j from by have := e.1; omega)).mp e
      rw [mem,mem,and_iff_right hj,and_iff_right (fj.lt.trans hj)]
      refine ⟨fun dj => ?_,fun dk => .cons fj dk⟩
      obtain ⟨w,dw,tw⟩ := terminal_path k
      have he : m = w := by
        by_contra ne
        exact prior _ hj ⟨m,w,tm,tw,ne,dj,.cons fj dw⟩
      exact he.symm ▸ dw
  have hr : 2 < r := hm.trans hmr
  have diff : ¬(a ∈ S ↔ b ∈ S) := by
    intro ha
    have hb := ((mem b).mp (ha.mp ((mem a).mpr ⟨fa.lt,da⟩))).2
    exact prior b fb.lt ⟨m,n,tm,tn,hlt.ne',hb,db⟩
  obtain ⟨u,v,cc⟩ := consecutive ((ray_iff hr).mpr fa) ((ray_iff hr).mpr fb) diff
  exact ⟨S,u,v,m,cut,cc,(mem _).mpr ⟨hmr,.stop m⟩,tm,mem⟩

/-- No reachability hypothesis. The two tests have identical first failures. -/
theorem collision_iff (B : ℕ) :
    (∃ r ≤ B, Collision r) ↔ ∃ r ≤ B, Breach r := by
  classical
  constructor
  · rintro ⟨r,hr,h⟩
    have ex : ∃ r, Collision r := ⟨r,h⟩
    obtain ⟨S,u,v,_,c,e,_⟩ :=
      first_collision (Nat.find_spec ex) (fun _ k => Nat.find_min ex k)
    exact ⟨Nat.find ex,(Nat.find_min' ex h).trans hr,S,u,v,c,e⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,h.collision⟩

theorem Breach.not_join {r : ℕ} (h : Breach r) : ¬JoinAt r := by
  obtain ⟨S,u,v,c,e⟩ := h
  have hu := e.left.1
  have hv := e.right.1
  intro hj
  obtain ⟨t,a,b⟩ := hj _ _ ((ray_iff (by omega)).mp e.left) ((ray_iff (by omega)).mp e.right)
  exact e.colors ((c.follow (by omega) a).trans (c.follow (by omega) b).symm)

/-- A finite, purely arithmetic replacement for local confluence checks,
with no assumption of global connectivity. -/
theorem finite_confluence (B : ℕ) :
    (∀ r ≤ B, JoinAt r) ↔ (∀ r ≤ B, ¬Breach r) := by
  constructor
  · exact fun h r hr b => b.not_join (h r hr)
  · intro h r hr u v au av
    obtain ⟨x,dx,tx⟩ := terminal_path u
    obtain ⟨y,dy,ty⟩ := terminal_path v
    have e : x = y := by
      by_contra ne
      obtain ⟨z,hz,b⟩ := (collision_iff B).mp
        ⟨r,hr,x,y,tx,ty,ne,.cons au dx,.cons av dy⟩
      exact h z hz b
    exact ⟨x,dx,e.symm ▸ dy⟩

theorem last_step {x m : ℕ} (d : Drain x m) (h : m < x) :
    ∃ z ≤ x, Fall z m := by
  induction d with
  | stop => omega
  | @cons x k m f d ih =>
    rcases (drains_le d).eq_or_lt with he|ht
    · exact ⟨x,le_rfl,he.symm ▸ f⟩
    obtain ⟨z,hl,e⟩ := ih ht
    exact ⟨z,hl.trans f.lt.le,e⟩

theorem last_offset {r m : ℕ} (d : Drain r m) (hm : 2 < m) (hl : m < r) :
    Ray r m ∨ 3*m ≤ r ∨ (offsets r m).Nonempty := by
  obtain ⟨z,hz,f⟩ := last_step d hl
  rcases hz.eq_or_lt with e|e
  · exact Or.inl ((ray_iff (hm.trans hl)).mpr (e ▸ f))
  by_cases h : 3*m ≤ r
  · exact Or.inr (Or.inl h)
  have ht := f.lt
  obtain ⟨hp,hq,hk⟩ := f.form (by omega)
  exact Or.inr (Or.inr ⟨z-m,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
    by omega,hq,by rwa [show 2*m+(z-m)=z+m by omega]⟩⟩)

/-- A hypothetical failure under global reachability forces simultaneous
failures of explicit central windows. The floor and both branches are
arithmetic witnesses. The direct and the large-overshoot cases are retained. -/
theorem hard_failure (h : ∀ n, PrimeReach n) (hg : ¬BinaryGoldbach) :
    ∃ (r m u v : ℕ) (S : Finset ℕ), 2 < m ∧ m < r ∧ ¬Split m ∧
      Cut r S ∧ Cross r S u v ∧ (∀ z, z ∈ S ↔ z < r ∧ Drain z m) ∧
      1 + (offsets r m).card ≤ (emptyCenters r m).card ∧
      (Ray r m ∨ 3*m ≤ r ∨ (offsets r m).Nonempty) ∧
      (∀ j < r, JoinAt j) ∧ ¬ JoinAt r := by
  classical
  have ex : ∃ z, Collision z := by
    by_contra e
    exact hg ((cut_criterion h).mpr (fun z b => e ⟨z,b.collision⟩))
  let r := Nat.find ex
  have hc : Collision r := Nat.find_spec ex
  have prior : ∀ j < r, ¬Collision j := fun _ k => Nat.find_min ex k
  obtain ⟨S,u,v,m,c,f,hm,_,mem⟩ := first_collision hc prior
  obtain ⟨h₁,h₂⟩ := c.inside m hm
  have min (z : ℕ) (hz : z ∈ S) := drains_le ((mem z).mp hz).2
  have dr : Drain r m := by
    by_cases hv : v ∈ S
    · exact .cons ((ray_iff (h₁.trans h₂)).mp f.right) ((mem v).mp hv).2
    have hu : u ∈ S := by
      by_contra hu
      exact f.colors (by simp [hu,hv])
    exact .cons ((ray_iff (h₁.trans h₂)).mp f.left) ((mem u).mp hu).2
  refine ⟨r,m,u,v,S,h₁,h₂,c.unsplit hm min,c,f,mem,c.many_empty hm min,
    last_offset dr h₁ h₂,?_,Breach.not_join ⟨S,u,v,c,f⟩⟩
  intro j hj
  exact (finite_confluence j).mpr
    (fun k hk b => prior k (lt_of_le_of_lt hk hj) b.collision) j le_rfl

end Xinghan.PeakDescent
