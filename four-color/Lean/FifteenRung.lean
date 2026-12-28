import FifteenEnergy

/-!
按平面端口 (e,a,b)、(e,c,d) 撤去横档。两侧接 a=d 与 b=c。
这是图上指定方向的拼接，不等同于把同一个旧端点的两条臂接上。
用偶子图检验是否留下桥。判据不输入合法三色。
-/

namespace Xinghan.Marked

variable {E : Type}

def rung (e a b c d : E) (t : List (Star E)) := (e,a,b)::(e,c,d)::t

def onNames (r : E → E) (t : List (Star E)) :=
  t.map fun v => (r v.1, r v.2.1, r v.2.2)

theorem onNames_edges (r : E → E) (t : List (Star E)) :
    edges (onNames r t) = (edges t).map r := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    obtain ⟨a,b,c⟩ := v
    change edges ((r a,r b,r c)::onNames r t) = _
    rw [edges,ih,edges]
    rfl

theorem push_mask {r : E → E} {t : List (Star E)} {p : E → Bool}
    (h : EvenAt t p) (u : ∀ i, p (r i) = p i) : EvenAt (onNames r t) p := by
  intro w m
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  simp only [u]
  exact h v k

theorem xor_even {t : List (Star E)} {p q : E → Bool} (a : EvenAt t p) (b : EvenAt t q) :
    EvenAt t (fun u => xor (p u) (q u)) := by
  intro v m
  have r := a v m
  have s := b v m
  have cancel (x y : Bool) : (x ^^ y) = false ↔ x = y := by cases x <;> cases y <;> decide
  rw [cancel] at r s
  change ((p v.1 ^^ q v.1) ^^ (p v.2.1 ^^ q v.2.1) ^^ (p v.2.2 ^^ q v.2.2)) = false
  rw [← r,← s]
  cases p v.1 <;> cases p v.2.1 <;> cases q v.1 <;> cases q v.2.1 <;> rfl

theorem rung_pair {e a b c d : E} {t : List (Star E)} {p : E → Bool}
    (h : EvenAt (rung e a b c d t) p) (k : p a = p d) : p b = p c := by
  have u := h (e,a,b) List.mem_cons_self
  have v := h (e,c,d) (List.mem_cons_of_mem _ List.mem_cons_self)
  change (p e ^^ p a ^^ p b) = false at u
  change (p e ^^ p c ^^ p d) = false at v
  rw [k] at u
  cases r : p e <;> cases s : p b <;> cases l : p c <;> cases m : p d <;>
    simp_all only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,Bool.true_eq_false]

def RungSupport (e a b c d : E) (t : List (Star E)) :=
  ∀ i ∈ edges t, ∃ p, EvenAt (rung e a b c d t) p ∧ p a = p d ∧ p i = true

theorem rung_support {e a b c d : E} {t : List (Star E)}
    (h : NoBridge (rung e a b c d t))
    (sep : ∀ i ∈ edges t, ∃ q, EvenAt (rung e a b c d t) q ∧ q a ≠ q d ∧ q i = false) :
    RungSupport e a b c d t := by
  intro i m
  have u : i ∈ edges (rung e a b c d t) := by simp [rung,edges,m]
  obtain ⟨p,f,l⟩ := h i u
  by_cases k : p a = p d
  · exact ⟨p,f,k,l⟩
  obtain ⟨q,g,j,r⟩ := sep i m
  refine ⟨_,xor_even f g,?_,by rw [l,r]; rfl⟩
  revert k j
  cases p a <;> cases p d <;> cases q a <;> cases q d <;> decide

variable [DecidableEq E]

def stitch (a b c d i : E) := if i = d then a else if i = c then b else i

theorem support_enough {e a b c d : E} {t : List (Star E)} (h : RungSupport e a b c d t) :
    NoBridge (onNames (stitch a b c d) t) := by
  intro j m
  rw [onNames_edges] at m
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨p,f,l,r⟩ := h i k
  have same : ∀ i, p (stitch a b c d i) = p i := by
    intro x
    unfold stitch
    split
    next e => rw [e,l]
    split
    next e => rw [e,rung_pair f l]
    rfl
  exact ⟨p,push_mask (fun v b => f v (by simp [rung,b])) same,(same i).trans r⟩

theorem disjoint_sides {e a b c d : E} {t : List (Star E)}
    (h : NoBridge (rung e a b c d t)) {p q : E → Bool}
    (f : EvenAt (rung e a b c d t) p) (g : EvenAt (rung e a b c d t) q)
    (u : p a ≠ p d) (v : q a ≠ q d)
    (apart : ∀ i ∈ edges t, p i = false ∨ q i = false) :
    NoBridge (onNames (stitch a b c d) t) := by
  apply support_enough (rung_support h _)
  intro i m
  rcases apart i m with y|y
  · exact ⟨p,f,u,y⟩
  exact ⟨q,g,v,y⟩

theorem support_necessary {e a b c d : E} {t : List (Star E)}
    (fresh : e ∉ edges t) (ua : a ≠ e) (ub : b ≠ e) (uc : c ≠ e) (ud : d ≠ e)
    (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ok : NoBridge (onNames (stitch a b c d) t)) : RungSupport e a b c d t := by
  intro i m
  have k : stitch a b c d i ∈ edges (onNames (stitch a b c d) t) := by
    rw [onNames_edges]
    exact List.mem_map_of_mem m
  obtain ⟨p,z,f⟩ := ok _ k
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

theorem support_iff {e a b c d : E} {t : List (Star E)}
    (fresh : e ∉ edges t) (ua : a ≠ e) (ub : b ≠ e) (uc : c ≠ e) (ud : d ≠ e)
    (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    NoBridge (onNames (stitch a b c d) t) ↔ RungSupport e a b c d t :=
  ⟨support_necessary fresh ua ub uc ud ac bd cd,support_enough⟩

end Xinghan.Marked
