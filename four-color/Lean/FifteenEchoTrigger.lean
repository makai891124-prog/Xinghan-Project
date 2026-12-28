import FifteenEchoNet
import FifteenEchoUnary

/-!
任一具有亮对角元的核心，只要对应三岔口满足用点恒等式和复制条件，就能提供两段的相等比较。边色的整体改名不能移除这些独立位。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

open Edge
variable {n : Nat} {E : Type}

/-- It is enough to locate any bright diagonal and an incident star.
    A cyclic relabelling then puts the two bright arms in the active pair. -/
theorem pick_pair {M : Matrix E} {p q r} (g : Corner M p q r)
    (k : Corner M r p q) (u : M p p=true) :
    (∀ x y, M (selectArm p q x) (selectArm p q y) = !(x ^^ y)) ∨
    (∀ x y, M (selectArm r p x) (selectArm r p y) = !(x ^^ y)) := by
  rcases has_mate g u with a|b
  · exact Or.inl (equality_gate g u a)
  exact Or.inr (equality_gate k b u)

theorem no_start {M : Matrix E} {p q r} (g : Corner M p q r)
    (u : ∀ x, M x x=false) (x y : Bool) :
    M (selectArm p q x) (selectArm p q y) = false := silent_gate g (u p) (u q) _ _

theorem brightness_pullback {D : Type} {M : Matrix E} {J : Matrix D}
    {copy : D → E} {includeOld : E → D}
    (h : ∀ e f, J e f = M (copy e) (copy f)) (k : ∀ c, copy (includeOld c)=c) :
    awake J ↔ awake M := by
  constructor
  · rintro ⟨e,f,u⟩
    exact ⟨copy e,copy f,(h e f).symm.trans u⟩
  rintro ⟨e,f,u⟩
  exact ⟨includeOld e,includeOld f,by rwa [h,k,k]⟩

theorem identifies (b : Bool) (w v : Word n) :
    measure b w=measure b v ↔ w=v := by
  constructor
  · intro h
    funext i
    cases b
    · rw [←(one_read w i).1,←(one_read v i).1,h]
    rw [←(one_read w i).2,←(one_read v i).2,h]
  intro h;rw [h]

theorem no_offset (b : Bool) (w v : Word n) (i j₀ : Bool)
    {f : P → P} (u : Function.Injective f) (joint : ∀ e, f (paint b w i e)=paint b v j₀ e) :
    w=v := by
  funext k
  have a : w k=true ↔ v k=true := by
    rw [←faithful b w i k,←faithful b v j₀ k,←joint,←joint,u.eq_iff]
  exact Bool.eq_iff_iff.mpr a

theorem six_compare :
    (QuietPlan (n:=6) 1 13 (fun _ => 0) ∧ ¬QuietPlan (n:=6) 1 12 (fun _ => 0)) ∧
    (Plan (n:=6) 10 (fun _ => 0) ∧ ¬Plan (n:=6) 9 (fun _ => 0)) := by
  rw [quiet_time (by decide),quiet_time (by decide),physical_time,physical_time]
  decide

end Xinghan.Marked.Contact.Span.Echo
