/-!
# Integer square-root towers (computational part, core only)

An element of level `n` is a nested pair: level 0 is an integer `E.b x`, and level `n + 1` is
`E.p a b` with `a b` of level `n`, meaning `a + b * s_{n+1}`. The ring is
`ℤ[s_1, ..., s_n] / (s_k ^ 2 - Δ_k)`, where `Δ_k` is an element of level `k - 1`.
The list `Ds = [Δ_n, ..., Δ_1]` (top level first) parametrises multiplication.

The functions `fN`, `fI`, `fE`, `fL` are identities (`fE x k = k x`) written so that the kernel's
lazy evaluator computes their argument once and passes literals to the continuation.
-/

namespace RK9.Tower

inductive E : Type
  | b : Int → E
  | p : E → E → E
  deriving Inhabited

universe u

def fN {α : Sort u} : Nat → (Nat → α) → α
  | 0, k => k 0
  | .succ m, k => k (.succ m)

def fI {α : Sort u} : Int → (Int → α) → α
  | .ofNat n, k => fN n (fun n => k (.ofNat n))
  | .negSucc n, k => fN n (fun n => k (.negSucc n))

def fE {α : Sort u} : E → (E → α) → α
  | .b i, k => fI i (fun i => k (.b i))
  | .p x y, k => fE x (fun x => fE y (fun y => k (.p x y)))

def fL {α : Sort u} : List E → (List E → α) → α
  | [], k => k []
  | x :: xs, k => fE x (fun x => fL xs (fun xs => k (x :: xs)))

def add : E → E → E
  | .b x, .b y => .b (x + y)
  | .p a b, .p c d => .p (add a c) (add b d)
  | x, _ => x

def neg : E → E
  | .b x => .b (-x)
  | .p a b => .p (neg a) (neg b)

def smul (k : Int) : E → E
  | .b x => .b (k * x)
  | .p a b => .p (smul k a) (smul k b)

/-- Product in the tower with parameters `Ds = [Δ_n, ..., Δ_1]` (Karatsuba form:
`(a + b s)(c + d s) = (ac + Δ bd) + ((a + b)(c + d) - ac - bd) s`). -/
def mul : List E → E → E → E
  | [], .b x, .b y => .b (x * y)
  | D :: Ds, .p a b, .p c d =>
      fE (mul Ds a c) fun ac => fE (mul Ds b d) fun bd =>
        .p (add ac (mul Ds D bd)) (add (mul Ds (add a b) (add c d)) (neg (add ac bd)))
  | _, x, _ => x

def beqE : E → E → Bool
  | .b x, .b y => x == y
  | .p a b, .p c d => beqE a c && beqE b d
  | _, _ => false

def isZ : E → Bool
  | .b x => x == 0
  | .p a b => isZ a && isZ b

def zero : Nat → E
  | 0 => .b 0
  | n + 1 => .p (zero n) (zero n)

def const (k : Int) : Nat → E
  | 0 => .b k
  | n + 1 => .p (const k n) (zero n)

/-- Shape check: `x` is an element of level `n`. -/
def wf : Nat → E → Bool
  | 0, .b _ => true
  | n + 1, .p a b => wf n a && wf n b
  | _, _ => false

/-- Sufficient test for positivity at the embedding `s_k = +sqrt(Δ_k)`:
`a + b s > 0` if `a > 0` and (`b = 0` or `b > 0` or `a^2 - b^2 Δ > 0`), or if `b > 0` and
`b^2 Δ - a^2 > 0`. -/
def pos : List E → E → Bool
  | [], .b x => decide (0 < x)
  | D :: Ds, .p a b =>
      (pos Ds a && (isZ b || pos Ds b || pos Ds (add (mul Ds a a) (neg (mul Ds D (mul Ds b b)))))) ||
      (pos Ds b && pos Ds (add (mul Ds D (mul Ds b b)) (neg (mul Ds a a))))
  | _, _ => false

end RK9.Tower
