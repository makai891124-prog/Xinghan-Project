import FifteenSink
import FifteenBinary

/-!
真正无条件成功的一类。输入只给边的左右端口，每端至多三条边。
不提供匹配、交替圈或着色。证明中给出可延拓性，程序只使用邻接表。
-/

namespace Xinghan.Marked

variable {V E : Type} {s : List E} {T : E → V} {c : E → P}
  {fs : List (Star E)} {e : E} {α : P}

def Narrow (s : List E) (T : E → V) :=
  ∀ e ∈ s, ∃ i j, ∀ k ∈ s, T k = T e → k = e ∨ k = i ∨ k = j

theorem Narrow.tail (h : Narrow (e::s) T) : Narrow s T := by
  intro x hx
  obtain ⟨i,j,k⟩ := h _ (List.mem_cons_of_mem _ hx)
  exact ⟨i,j,fun _ m => k _ (List.mem_cons_of_mem _ m)⟩

theorem spare (i j : P) : ∃ r, r ≠ i ∧ r ≠ j := by
  by_cases eq : i = j
  · subst j
    cases i
    · exact ⟨.a,by decide⟩
    · exact ⟨.b,by decide⟩
    exact ⟨.z,by decide⟩
  refine ⟨-(i+j),?_⟩
  cases i <;> cases j <;> first | exact False.elim (eq rfl) | decide

theorem free_slot (h : Narrow (e::s) T) (hn : e ∉ s) (c : E → P) :
    ∃ r, Missing s T c (T e) r := by
  obtain ⟨i,j,t⟩ := h e List.mem_cons_self
  obtain ⟨r,u,v⟩ := spare (c i) (c j)
  refine ⟨r,?_⟩
  intro x hx g
  rcases t x (List.mem_cons_of_mem _ hx) g with rfl|rfl|rfl
  · exact False.elim (hn hx)
  · exact Ne.symm u
  exact Ne.symm v

section
variable [DecidableEq E]

theorem separate_cons (n : e ∉ s) (h : Separates s T c) (m : Missing s T c (T e) α) :
    Separates (e::s) T (put e α c) := by
  have no (x : E) (a : x ∈ s) : x ≠ e := fun u => n (u ▸ a)
  intro x hx y hy t eq
  rcases List.mem_cons.mp hx with rfl|i <;> rcases List.mem_cons.mp hy with rfl|j
  · rfl
  · rw [put_at,put_off (no _ j)] at eq
    exact False.elim (m _ j t.symm eq.symm)
  · rw [put_off (no _ i),put_at] at eq
    exact False.elim (m _ i t eq)
  rw [put_off (no _ i),put_off (no _ j)] at eq
  exact h _ i _ j t eq

theorem color_ports (s : List E) (hs : s.Nodup) (L R : E → V) (l : Narrow s L) (r : Narrow s R) :
    ∃ d, Separates s L d ∧ Separates s R d := by
  induction s with
  | nil => exact ⟨bare,by simp [Separates]⟩
  | cons x s ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp hs
    obtain ⟨d,i,j⟩ := ih h l.tail r.tail
    obtain ⟨_,p⟩ := free_slot l n d
    obtain ⟨_,q⟩ := free_slot r n d
    obtain ⟨f,u,v,g,k⟩ := synchronize_miss i j p q
    exact ⟨_,separate_cons n u g,separate_cons n v k⟩

end

def AllAt (T : E → Star E) (v : Star E) := ∀ e, Hit v e → T e = v

/-- A certificate only of the two sides. Each input edge is present in both endpoint triples. -/
def TwoSides (fs : List (Star E)) :=
  ∃ L R : E → Star E, (∀ e ∈ edges fs, Hit (L e) e ∧ Hit (R e) e) ∧
    ∀ v ∈ fs, AllAt L v ∨ AllAt R v

theorem ports_narrow (T : E → Star E) (s : List E) (h : ∀ e ∈ s, Hit (T e) e) :
    Narrow s T := by
  intro e he
  have hit (k : E) (hk : k ∈ s) (t : T k = T e) : Hit (T e) k := t ▸ h k hk
  have a := h e he
  rcases a with a|a|a
  · refine ⟨(T e).2.1,(T e).2.2,fun k hk t => ?_⟩
    exact (hit k hk t).imp (fun eq => eq.trans a.symm) id
  · refine ⟨(T e).1,(T e).2.2,fun k hk t => ?_⟩
    have := hit k hk t
    unfold Hit at this
    grind only
  refine ⟨(T e).1,(T e).2.1,fun k hk t => ?_⟩
  have := hit k hk t
  unfold Hit at this
  grind only

theorem port_good {T : E → Star E} (p : Separates s T c) (v : Star E) (h : onStar s v)
    (t : AllAt T v) (m : v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1) : passes v c := by
  have a := t v.1 (.inl rfl)
  have b := t v.2.1 (.inr (.inl rfl))
  have d := t v.2.2 (.inr (.inr rfl))
  rw [passes,sum_zero_iff]
  exact ⟨fun k => m.1 (p _ h.1 _ h.2.1 (a.trans b.symm) k),
    fun k => m.2.1 (p _ h.2.1 _ h.2.2 (b.trans d.symm) k),
    fun k => m.2.2 (p _ h.2.2 _ h.1 (d.trans a.symm) k)⟩

theorem bipartite_proper (n : NoLoop fs) (t : TwoSides fs) : ∃ d, Proper fs d := by
  classical
  obtain ⟨L,R,a,b⟩ := t
  have l := ports_narrow L (names fs) (fun _ i => (a _ ((mem_dedup _ _).mp i)).1)
  have r := ports_narrow R (names fs) (fun _ i => (a _ ((mem_dedup _ _).mp i)).2)
  obtain ⟨d,p,q⟩ := color_ports _ (names_nodup fs) L R l r
  refine ⟨d,fun v hv => ?_⟩
  have k := names_cover fs v hv
  rcases b v hv with e|e
  · exact port_good p v k e (n v hv)
  exact port_good q v k e (n v hv)

variable [DecidableEq E]

theorem bipartite_build (n : NoLoop fs) (t : TwoSides fs) :
    ∃ d, build fs = some d ∧ score fs d = 1 := by
  obtain ⟨d,h⟩ := (build_iff fs).mpr (bipartite_proper n t)
  exact ⟨d,h,build_sound _ h⟩

theorem bipartite_one (n : NoLoop fs) (t : TwoSides fs) (m : Paired fs)
    (b : NoBridge fs) (w : NoTheta fs) :
    ∃ d, oneBuild fs = some d ∧ score fs d = 1 ∧ ∀ e, dots (d e) ≤ 1 := by
  obtain ⟨d,h⟩ := (oneBuild_iff n m b w).mpr (bipartite_proper n t)
  exact ⟨d,h,oneBuild_sound h⟩

end Xinghan.Marked
