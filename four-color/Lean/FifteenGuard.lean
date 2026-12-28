import FifteenRung

/-!
预报撤去一根横档后哪些实边将失去偶子图的支撑。
第一步只用旧图上的二进制试验。第二步给定完整的面坐标，
证明旧图上两张对面共享的边恰好是全部危险边。
-/

namespace Xinghan.Marked.Forecast

variable {E F : Type}

def Lit (fs : List (Star E)) (i : E) := ∃ p, EvenAt fs p ∧ p i = true

def Tied (fs : List (Star E)) (a d i : E) :=
  ∀ p, EvenAt fs p → (p a ^^ p d) = p i

theorem paired_iff {fs : List (Star E)} {a d i : E} (h : Lit fs i) :
    (∃ p, EvenAt fs p ∧ p a = p d ∧ p i = true) ↔ ¬ Tied fs a d i := by
  constructor
  · rintro ⟨p,u,v,w⟩ k
    have r := k p u
    rw [v,w] at r
    revert r
    cases p d <;> decide
  intro n
  apply Classical.byContradiction
  intro no
  apply n
  obtain ⟨q,g,hq⟩ := h
  have bad (p : E → Bool) (f : EvenAt fs p) (pi : p i = true) : p a ≠ p d :=
    fun eq => no ⟨p,f,eq,pi⟩
  have y := bad q g hq
  intro p f
  cases k : p i with
  | true =>
    have z := bad p f k
    revert z
    cases p a <;> cases p d <;> decide
  | false =>
    have z := bad _ (xor_even f g) (by rw [k,hq]; rfl)
    change (p a ^^ q a) ≠ (p d ^^ q d) at z
    revert z y
    cases p a <;> cases p d <;> cases q a <;> cases q d <;> decide

variable {e a b c d i : E} {t : List (Star E)} [DecidableEq E]

structure Ports (e a b c d : E) (t : List (Star E)) : Prop where
  fresh : e ∉ edges t
  ua : a ≠ e
  ub : b ≠ e
  uc : c ≠ e
  ud : d ≠ e
  ac : a ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem transfer (ports : Ports e a b c d t) (m : i ∈ edges t) :
    Lit (onNames (stitch a b c d) t) (stitch a b c d i) ↔
    ∃ p, EvenAt (rung e a b c d t) p ∧ p a = p d ∧ p i = true := by
  obtain ⟨fresh,ua,ub,uc,ud,ac,bd,cd⟩ := ports
  constructor
  · rintro ⟨p,z,f⟩
    let q := fun x => if x = e then (p a ^^ p b) else p (stitch a b c d x)
    have y : q e = (p a ^^ p b) := by simp [q]
    have off (x : E) (h : x ∈ edges t) : q x = p (stitch a b c d x) :=
      ite_eq_right (fun u : x = e => fresh (u ▸ h))
    have ya : q a = p a := by simp [q,ua,stitch,ac]
    have yb : q b = p b := by simp [q,ub,stitch,bd]
    have yc : q c = p b := by simp [q,uc,stitch,cd]
    have yd : q d = p a := by simp [q,ud,stitch]
    refine ⟨q,?_,ya.trans yd.symm,(off i m).trans f⟩
    intro w g
    rcases List.mem_cons.mp g with rfl|g
    · simp only [y,ya,yb]
      cases p a <;> cases p b <;> rfl
    rcases List.mem_cons.mp g with rfl|g
    · simp only [y,yc,yd]
      cases p a <;> cases p b <;> rfl
    rw [off _ (hit_mem g (Or.inl rfl)),off _ (hit_mem g (Or.inr (Or.inl rfl))),
        off _ (hit_mem g (Or.inr (Or.inr rfl)))]
    exact z _ (List.mem_map_of_mem (f:=fun v => (stitch a b c d v.1,
      stitch a b c d v.2.1,stitch a b c d v.2.2)) g)
  rintro ⟨p,f,l,r⟩
  have same : ∀ i, p (stitch a b c d i) = p i := by
    intro x
    unfold stitch
    split
    next e => rw [e,l]
    split
    next e => rw [e,rung_pair f l]
    rfl
  exact ⟨p,push_mask (fun v b => f v (by simp [rung,b])) same,(same i).trans r⟩

theorem before (ports : Ports e a b c d t) (m : i ∈ edges t)
    (old : NoBridge (rung e a b c d t)) :
    Lit (onNames (stitch a b c d) t) (stitch a b c d i) ↔
    ¬ Tied (rung e a b c d t) a d i :=
  (transfer ports m).trans (paired_iff (old i (by simp [rung,edges,m])))


variable {fs : List (Star E)} {side : E → F × F} {x u v : F}

section
omit [DecidableEq E]

def Joins (side : E → F × F) (i : E) (u v : F) :=
  side i = (u,v) ∨ side i = (v,u)

def mark (side : E → F × F) (f : F → Bool) (i : E) :=
  f (side i).1 ^^ f (side i).2

structure Atlas (fs : List (Star E)) (side : E → F × F) : Prop where
  sound : ∀ f, EvenAt fs (mark side f)
  exactOn : ∀ p, EvenAt fs p → ∃ f, ∀ i ∈ edges fs, p i = mark side f i

theorem read (h : Joins side i u v) (f : F → Bool) :
    mark side f i = (f u ^^ f v) := by
  unfold mark
  rcases h with h|h <;> rw [h]
  change (f v ^^ f u) = (f u ^^ f v)
  cases f u <;> cases f v <;> rfl

theorem lit_iff (m : i ∈ edges fs) (chart : Atlas fs side) :
    Lit fs i ↔ (side i).1 ≠ (side i).2 := by
  constructor
  · rintro ⟨p,k,r⟩ eq
    obtain ⟨f,s⟩ := chart.exactOn p k
    rw [s i m,mark,eq] at r
    revert r
    cases f (side i).2 <;> decide
  intro ne
  classical
  refine ⟨_,chart.sound (fun w => decide ((side i).1 = w)),?_⟩
  simp [mark, ne]

theorem pair_ext {j k : F} (ne : j ≠ k)
    (r : ∀ f : F → Bool, (f u ^^ f v) = (f j ^^ f k)) :
    (j,k) = (u,v) ∨ (j,k) = (v,u) := by
  classical
  have left : u = j ∨ v = j := by
    by_cases a : u = j
    · exact .inl a
    by_cases b : v = j
    · exact .inr b
    have p := r (fun w => decide (w = j))
    simp [a,b,Ne.symm ne] at p
  have right : u = k ∨ v = k := by
    by_cases a : u = k
    · exact .inl a
    by_cases b : v = k
    · exact .inr b
    have p := r (fun w => decide (w = k))
    simp [a,b,ne] at p
  rcases left with l|l <;> rcases right with q|q
  · exact (ne (l.symm.trans q)).elim
  · exact .inl (by rw [l,q])
  · exact .inr (by rw [l,q])
  · exact (ne (l.symm.trans q)).elim

theorem opposite (l : Joins side a x u) (r : Joins side d x v) (f : F → Bool) :
    (mark side f a ^^ mark side f d) = (f u ^^ f v) := by
  rw [read l,read r]
  cases f x <;> cases f u <;> cases f v <;> rfl

theorem tied_iff (ma : a ∈ edges fs) (md : d ∈ edges fs) (mi : i ∈ edges fs)
    (chart : Atlas fs side) (old : Lit fs i)
    (l : Joins side a x u) (r : Joins side d x v) :
    Tied fs a d i ↔ Joins side i u v := by
  constructor
  · intro h
    apply pair_ext ((lit_iff mi chart).mp old)
    intro f
    rw [← opposite l r]
    exact h _ (chart.sound f)
  intro h p k
  obtain ⟨f,s⟩ := chart.exactOn p k
  rw [s a ma,s d md,s i mi,opposite l r,read h]

end

theorem predict (ports : Ports e a b c d t) (m : i ∈ edges t)
    (old : NoBridge (rung e a b c d t))
    (chart : Atlas (rung e a b c d t) side)
    (l : Joins side a x u) (r : Joins side d x v) :
    Lit (onNames (stitch a b c d) t) (stitch a b c d i) ↔
    ¬ Joins side i u v := by
  have m' : i ∈ edges (rung e a b c d t) := by simp [rung,edges,m]
  rw [before ports m old,
    tied_iff (by simp [rung,edges]) (by simp [rung,edges]) m' chart (old i m') l r]

theorem all_clear (ports : Ports e a b c d t) (old : NoBridge (rung e a b c d t))
    (chart : Atlas (rung e a b c d t) side)
    (l : Joins side a x u) (r : Joins side d x v) :
    NoBridge (onNames (stitch a b c d) t) ↔ ∀ i ∈ edges t, ¬ Joins side i u v := by
  constructor
  · intro h i m
    apply (predict ports m old chart l r).mp
    apply h
    rw [onNames_edges]
    exact List.mem_map_of_mem m
  intro h j m
  rw [onNames_edges] at m
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact (predict ports hi old chart l r).mpr (h i hi)

end Xinghan.Marked.Forecast
