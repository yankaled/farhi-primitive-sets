import Farhi.Basic

/-! Elementary comparison functions for the odd zeta series. -/

noncomputable section
namespace Farhi

def V (x : ℝ) : ℝ := 1 - x^2 - 0.3*x*(1+x)*(1-x)^2

def U (x : ℝ) : ℝ := 1 - x^2 - 0.5*x^2*(1-x)^2

def Ustar (t : ℝ) : ℝ :=
  (1 - (Real.exp (-t))^2) * (1 - 0.255 * Real.exp (-1.1*t) * (1 - Real.exp (-t)))

def Zplus (t : ℝ) : ℝ :=
  1 + Real.exp (-1.09*t) / 3 + Real.exp (-1.38*t) / (2*t)

def Zminus (t : ℝ) : ℝ :=
  1 + Real.exp (-1.10*t) / 3 + (1/(2*t) + 1/10) * Real.exp (-1.61*t)

end Farhi
