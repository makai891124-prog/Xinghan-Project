import FifteenBudget

/-!
只测一组边的充要性中的充分方向。如果在这组边上相同的两份合法赋值
在全部边上一致，则这些边上的标记足以探测是否存在合法赋值。
用加法方程或指数方程消元可验证更强的、完全线性的充分条件。
-/

namespace Xinghan.Marked
open Q
variable {E : Type} {s l : List E} {fs : List (Star E)}

def Pins (fs : List (Star E)) (l : List E) :=
  ∀ b c, Proper fs b → Proper fs c → (∀ e ∈ l, b e = c e) → ∀ e ∈ edges fs, b e = c e

def FreeColumns (fs : List (Star E)) (l : List E) :=
  ∀ u, (∀ v ∈ fs, total v u = .z) → (∀ e ∈ l, u e = .z) → ∀ e ∈ edges fs, u e = .z

theorem linear_pins (t : FreeColumns fs l) : Pins fs l := by
  intro b c p q h
  have g (v : Star E) (hv : v ∈ fs) : total v (fun e => b e + -c e) = .z := by
    rw [total_sub,((pass_split ..).mp (p v hv)).1,((pass_split ..).mp (q v hv)).1,pn]
  intro e m
  exact (cancelp _ _).mp (t _ g (fun i hi => (cancelp ..).mpr (h i hi)) e m)

def onlyOn (l : List E) (d : E → P) := ∀ x, x ∉ l → d x = .z

def inspect : List E → (E → P) → Row E → Row E
  | [], _, f => f
  | x::xs, b, f => inspect xs b (fun c => if c x = b x then f c else 0)

theorem inspect_at (l : List E) (b : E → P) (f : Row E) (c : E → P)
    (h : ∀ e ∈ l, c e = b e) : inspect l b f c = f c := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [inspect,ih _ (fun e m => h e (List.mem_cons_of_mem _ m))]
    simp [h x List.mem_cons_self]

theorem inspect_nz (l : List E) (b : E → P) (f : Row E) (c : E → P)
    (h : inspect l b f c ≠ 0) : f c ≠ 0 ∧ ∀ e ∈ l, c e = b e := by
  induction l generalizing f with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    rw [inspect] at h
    obtain ⟨a,k⟩ := ih _ h
    by_cases t : c x = b x
    · simp [t] at a
      exact ⟨a,by simpa using And.intro t k⟩
    simp [t] at a

variable [DecidableEq E]

theorem no_signal (s : List E) (hs : s.Nodup) (l : List E) (w : ∀ e ∈ l, e ∈ s)
    (b : E → P) (f : Row E) (h : ∀ d, onlyOn l d → read s f d = 0) :
    read s (inspect l b f) bare = 0 := by
  induction l generalizing f with
  | nil => exact h _ (fun _ _ => rfl)
  | cons x xs ih =>
    rw [inspect]
    apply ih (fun e m => w e (List.mem_cons_of_mem _ m))
    intro d t
    have eq (i : P) : read s f (bump x i d) = 0 := by
      apply h
      intro y hy
      simp only [List.mem_cons,not_or] at hy
      rw [bump_off hy.1,t y hy.2]
    have e : read s f d = 0 := by simpa using eq .z
    simp only [choose_phase]
    have m := w x List.mem_cons_self
    rw [read_add,read_add,read_scale,read_scale]
    have a : read s (fun c => exp (c x) * f c) d = 0 :=
      (read_shift s hs x m .a f d).trans (eq .a)
    have k : read s (fun c => exp (-c x) * f c) d = 0 :=
      (read_shift s hs x m .b f d).trans (eq .b)
    rw [e,a,k,mul0,mul0,add0,add0]

theorem pin_read (w : ∀ e ∈ l, e ∈ names fs) (m : Pins fs l)
    {b : E → P} (h : Proper fs b) :
    read (names fs) (inspect l b (test fs)) bare = 1 := by
  let f := inspect l b (test fs)
  have eq (c : E → P) (a : ∀ e ∈ names fs, b e = c e) : f c = 1 := by
    unfold f
    rw [inspect_at _ _ _ _ (fun e he => (a _ (w _ he)).symm)]
    exact test_ok _ _ (proper_agrees (names_cover fs) a h)
  have nz (c : E → P) (z : f c ≠ 0) : ∀ e ∈ names fs, b e = c e := by
    obtain ⟨i,j⟩ := inspect_nz l b (test fs) c z
    have tc := (test_one fs c).mp ((bit_ne ((test_live fs c).1)).mp i)
    exact fun e k => m b c h tc (fun _ a => (j _ a).symm) _ ((mem_dedup _ _).mp k)
  have sym (c k : E → P) (a : centered (names fs) b c k) (z : f c ≠ 0) : f k = 1 := by
    apply eq
    intro e he
    rw [← a _ he,← nz c z e he,pp,nn]
  rw [odd_sum _ (names_nodup fs) b f]
  · exact eq _ (fun e he => by simp [mask,he])
  intro c k a
  by_cases z : f c = 0
  · have u : f k = 0 := Classical.byContradiction fun ne =>
      one_nz ((sym k c (center_symm a) ne).symm.trans z)
    rw [u,z]
  exact (eq c (nz c z)).trans (sym c k a z).symm

theorem pin_signal (w : ∀ e ∈ l, e ∈ names fs) (m : Pins fs l)
    (p : ∃ b, Proper fs b) : ∃ d, onlyOn l d ∧ score fs d ≠ 0 := by
  obtain ⟨b,h⟩ := p
  have odd := pin_read w m h
  apply Classical.byContradiction
  intro none
  have g : ∀ d, onlyOn l d → score fs d = 0 :=
    fun d t => Classical.byContradiction fun r => none ⟨d,t,r⟩
  exact one_nz (odd.symm.trans (no_signal _ (names_nodup fs) l w b _ g))

theorem scope_mass (s : List E) (hs : s.Nodup) {d : E → P} (p : onlyOn l d) :
    mass s d + mass s (fun e => -d e) ≤ 3 * l.length := by
  induction s generalizing l d with
  | nil => simp [mass]
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [mass,mass]
    by_cases hx : x ∈ l
    · have t : onlyOn (l.erase x) (put x .z d) := by
        intro y hy
        by_cases eq : y = x
        · rw [eq,put_at]
        rw [put_off eq,p _ (fun u => hy ((List.mem_erase_of_ne eq).mpr u))]
      have eq : ∀ z ∈ s, put x .z d z = d z :=
        fun z hz => put_off (fun e : z = x => hn (e ▸ hz)) ..
      have off (k : List E) (u : ∀ z ∈ k, put x .z d z = d z) :
          mass k (put x .z d) = mass k d ∧
          mass k (fun e => -put x .z d e) = mass k (fun e => -d e) := by
        induction k with
        | nil => exact ⟨rfl,rfl⟩
        | cons y k j =>
          obtain ⟨a,b⟩ := j (fun z hz => u z (List.mem_cons_of_mem _ hz))
          simp only [mass,u y List.mem_cons_self,a,b,and_self]
      have g := ih ht t
      rw [List.length_erase_of_mem hx,(off s eq).1,(off s eq).2] at g
      have ne : 0 < l.length := List.length_pos_of_mem hx
      have z : dots (d x) + dots (-d x) ≤ 3 := by cases d x <;> decide
      omega
    rw [p x hx,show -P.z = .z from rfl,dots,Nat.zero_add,Nat.zero_add]
    exact ih ht p

theorem window_bound (w : ∀ e ∈ l, e ∈ names fs) (m : Pins fs l)
    {d : E → P} (k : Cheapest fs d) : 2 * mass (names fs) d ≤ 3 * l.length := by
  have p := (marked_iff _ (names_nodup fs) _ (names_cover fs)).mp
    ⟨d,by change score fs d ≠ 0; rw [k.1]; exact one_nz⟩
  obtain ⟨r,t,h⟩ := pin_signal w m p
  have a := k.2 r h
  have b := k.2 (fun e => -r e) (by rw [score_neg]; exact h)
  have u := scope_mass _ (names_nodup fs) t
  omega

end Xinghan.Marked
