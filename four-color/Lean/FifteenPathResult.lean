import FifteenPathPhysical

/-!
任何满足所列实边条件的询问集都可往返翻译。P 的精确答案是两行容量判据，U 即使无限增加有限预算也无法认回一个未知开关。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

open Compass

def charge (f : Face) (c : Spent n) (q : Query n) (u : Bool) : Spent n :=
  fun w => c w+if Compass.read (f,w) q=u then 0 else 1

inductive Learn (R : Query n → Prop) (f : Face) : Nat → Spent n → Prop where
  | done {t c} (h : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) : Learn R f t c
  | probe {t c q} (a : R q) (h : ∀ b, Learn R f t (charge f c q b)) : Learn R f (t+1) c

variable {R : Query n → Prop} {f : Face} {t : Nat} {c : Spent n}

theorem forget_geometry (g : Menu R) (h : Learn R f t c) : Survey (zig n) t c := by
  induction h with
  | done p => exact Survey.done p
  | @probe t c q u _ ih =>
    obtain ⟨k,l,b,r,p⟩ := signed f (g.rule _ u)
    apply Survey.query r
    intro a
    have z : step c l a=charge f c q (a ^^ b) := by
      funext w;simp [charge,step,p]
    rw [z];exact ih _

theorem ask_geometry (g : Menu R) (p : Compass.parity f=true)
    (h : Walk (bench n).order t c) : Learn R f t c := by
  induction h with
  | done u => exact Learn.done u
  | @askOne t c l u _ ih =>
    obtain ⟨q,b,r,y⟩ := place g p u
    apply Learn.probe r
    intro a
    have z : charge f c q a=step c l (a ^^ b) := by
      funext w
      simp only [charge,step,y]
      cases b <;> cases a <;> cases ask w l <;> rfl
    rw [z];exact ih _

theorem face_exact (g : Menu R) (p : Compass.parity f=true) (d : Nat) :
    Learn R f (n+d) (fun _ => 0) ↔ works ((n+1)/2) (n/2) d=true := by
  rw [← pair_test (bench n).order (lengths n) d]
  exact ⟨fun h => execute _ (allocate (forget_geometry g h)),ask_geometry g p⟩

theorem face_count (g : Menu R) (p : Compass.parity f=true) {d : Nat} (a : 0<d) :
    Learn R f (n+(d+1)) (fun _ => 0) ↔ n/2+d+1≤2^d := by
  rw [face_exact g p,←pair_test (bench n).order (lengths n)]
  exact alternating _ a

theorem collapse (g : Menu R) (p : Compass.parity f=false)
    (h : Learn R f t c) (x y : Word n) (a : c x≤1) (b : c y≤1) : x=y := by
  induction h with
  | done u => exact u _ _ a b
  | @probe t c q u _ ih =>
    have d := silent p x y (g.rule q u)
    exact ih (Compass.read (f,x) q) (by simp [charge,a]) (by simp [charge,d,b])

theorem invisible (g : Menu R) (p : Compass.parity f=false) (a : 0<n) (t : Nat) :
    ¬ Learn R f t (fun _ => 0) := by
  intro h
  have d := collapse g p h (zero n) (fun _ => true) (by decide) (by decide)
  have z : false=true := congrFun d ⟨0,a⟩
  contradiction

end Xinghan.Marked.Contact.Span.Echo.Local
