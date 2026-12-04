using System;
using System.Diagnostics;
using System.Drawing;
using System.IO;
using System.Text.RegularExpressions;
using System.Windows.Forms;

namespace KimiRuLauncher
{
    public class LauncherForm : Form
    {
        private Label statusLabel;
        private Label detailLabel;
        private Button installButton;
        private Button restoreButton;
        private Button checkButton;
        private Button folderButton;
        private Panel confirmPanel;
        private Label confirmMessage;
        private Panel successPanel;
        private Label successTitle;
        private Label successDetail;

        public LauncherForm()
        {
            Text = "Kimi Code — русский язык";
            ClientSize = new Size(540, 360);
            FormBorderStyle = FormBorderStyle.FixedDialog;
            StartPosition = FormStartPosition.Manual;
            Location = new Point((Screen.PrimaryScreen.WorkingArea.Width - 540) / 2, (Screen.PrimaryScreen.WorkingArea.Height - 360) / 2);
            MaximizeBox = false;
            BackColor = Color.FromArgb(14, 19, 32);
            ForeColor = Color.FromArgb(235, 240, 250);
            Font = new Font("Segoe UI", 10F);

            Panel header = new Panel();
            header.Dock = DockStyle.Top;
            header.Height = 96;
            header.BackColor = Color.FromArgb(20, 34, 74);
            Controls.Add(header);

            Label title = new Label();
            title.Text = "KIMI CODE  ·  RUSSIAN";
            title.Font = new Font("Segoe UI Semibold", 17F);
            title.ForeColor = Color.White;
            title.Location = new Point(24, 18);
            title.Size = new Size(490, 30);
            header.Controls.Add(title);

            Label subtitle = new Label();
            subtitle.Text = "Установка и восстановление русского интерфейса";
            subtitle.ForeColor = Color.FromArgb(170, 190, 225);
            subtitle.Location = new Point(24, 54);
            subtitle.Size = Size;
            header.Controls.Add(subtitle);

            installButton = MakeButton("Установить русский", 24, 126, Color.FromArgb(42, 102, 255));
            installButton.Click += InstallClick;
            Controls.Add(installButton);

            restoreButton = MakeButton("Вернуть английский", 24, 186, Color.FromArgb(54, 66, 92));
            restoreButton.Click += RestoreClick;
            Controls.Add(restoreButton);

            checkButton = MakeButton("Проверить версию", 290, 126, Color.FromArgb(54, 66, 92));
            checkButton.Click += CheckClick;
            Controls.Add(checkButton);

            folderButton = MakeButton("Открыть папку", 290, 186, Color.FromArgb(54, 66, 92));
            folderButton.Click += FolderClick;
            Controls.Add(folderButton);

            statusLabel = new Label();
            statusLabel.Text = "Готово к работе";
            statusLabel.Location = new Point(24, 254);
            statusLabel.Size = new Size(492, 28);
            statusLabel.Font = new Font("Segoe UI Semibold", 12F);
            statusLabel.ForeColor = Color.FromArgb(106, 224, 164);
            Controls.Add(statusLabel);

            detailLabel = new Label();
            detailLabel.Text = "Закройте Kimi Code перед установкой. Программа сделает это сама.";
            detailLabel.Location = new Point(24, 288);
            detailLabel.Size = new Size(492, 48);
            detailLabel.ForeColor = Color.FromArgb(165, 180, 205);
            Controls.Add(detailLabel);
            BuildOverlays();
        }

        private void BuildOverlays()
        {
            confirmPanel = new Panel();
            confirmPanel.Location = new Point(24, 120);
            confirmPanel.Size = new Size(492, 210);
            confirmPanel.BackColor = Color.FromArgb(26, 38, 70);
            confirmPanel.Visible = false;
            Controls.Add(confirmPanel);

            Label confirmTitle = new Label();
            confirmTitle.Text = "Kimi Code сейчас запущен";
            confirmTitle.Font = new Font("Segoe UI Semibold", 16F);
            confirmTitle.ForeColor = Color.White;
            confirmTitle.Location = new Point(22, 20);
            confirmTitle.Size = new Size(448, 30);
            confirmPanel.Controls.Add(confirmTitle);

            confirmMessage = new Label();
            confirmMessage.Text = "Закрыть приложение и продолжить?";
            confirmMessage.Location = new Point(22, 62);
            confirmMessage.Size = new Size(448, 42);
            confirmMessage.ForeColor = Color.FromArgb(178, 196, 228);
            confirmPanel.Controls.Add(confirmMessage);

            Button confirmContinue = MakeButton("Закрыть и продолжить", 22, 126, Color.FromArgb(42, 102, 255));
            confirmContinue.Size = new Size(220, 46);
            confirmContinue.Click += ConfirmContinueClick;
            confirmPanel.Controls.Add(confirmContinue);

            Button confirmCancel = MakeButton("Отмена", 258, 126, Color.FromArgb(54, 66, 92));
            confirmCancel.Size = new Size(212, 46);
            confirmCancel.Click += ConfirmCancelClick;
            confirmPanel.Controls.Add(confirmCancel);

            successPanel = new Panel();
            successPanel.Location = new Point(24, 120);
            successPanel.Size = new Size(492, 210);
            successPanel.BackColor = Color.FromArgb(18, 55, 46);
            successPanel.Visible = false;
            Controls.Add(successPanel);

            successTitle = new Label();
            successTitle.Text = "Готово! Русский установлен";
            successTitle.Font = new Font("Segoe UI Semibold", 18F);
            successTitle.ForeColor = Color.FromArgb(111, 235, 174);
            successTitle.Location = new Point(22, 22);
            successTitle.Size = new Size(448, 34);
            successPanel.Controls.Add(successTitle);

            successDetail = new Label();
            successDetail.Text = "Kimi Code готов к запуску.";
            successDetail.Location = new Point(22, 66);
            successDetail.Size = new Size(448, 48);
            successDetail.ForeColor = Color.FromArgb(200, 235, 220);
            successPanel.Controls.Add(successDetail);

            Button openButton = MakeButton("Открыть Kimi Code", 22, 130, Color.FromArgb(42, 160, 110));
            openButton.Size = new Size(220, 46);
            openButton.Click += OpenKimiClick;
            successPanel.Controls.Add(openButton);

            Button hideButton = MakeButton("Понятно", 258, 130, Color.FromArgb(40, 78, 68));
            hideButton.Size = new Size(212, 46);
            hideButton.Click += HideSuccessClick;
            successPanel.Controls.Add(hideButton);
        }

        private Button MakeButton(string text, int x, int y, Color color)
        {
            Button button = new Button();
            button.Text = text;
            button.Location = new Point(x, y);
            button.Size = new Size(242, 46);
            button.FlatStyle = FlatStyle.Flat;
            button.FlatAppearance.BorderSize = 0;
            button.BackColor = color;
            button.ForeColor = Color.White;
            button.Font = new Font("Segoe UI Semibold", 10F);
            button.Cursor = Cursors.Hand;
            return button;
        }

        private string KimiExecutable()
        {
            string overridePath = Environment.GetEnvironmentVariable("KIMI_RU_LAUNCHER_EXE");
            if (!string.IsNullOrEmpty(overridePath)) return overridePath;
            return Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "Programs", "Kimi Code", "Kimi Code.exe");
        }

        private string PatcherPath()
        {
            string overridePath = Environment.GetEnvironmentVariable("KIMI_RU_PATCHER_PATH");
            if (!string.IsNullOrEmpty(overridePath)) return overridePath;
            return Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "patcher.mjs");
        }

        private bool CloseKimiGracefully()
        {
            Process[] processes = Process.GetProcessesByName("Kimi Code");
            if (processes.Length == 0) return true;
            foreach (Process process in processes)
            {
                try { process.CloseMainWindow(); }
                catch { }
            }
            for (int i = 0; i < 16; i++)
            {
                System.Threading.Thread.Sleep(500);
                bool anyRunning = false;
                foreach (Process process in Process.GetProcessesByName("Kimi Code")) anyRunning = true;
                if (!anyRunning) return true;
            }
            return false;
        }

        private bool KimiIsRunning()
        {
            return Process.GetProcessesByName("Kimi Code").Length > 0;
        }

        private void SetBusy(bool busy)
        {
            installButton.Enabled = !busy;
            restoreButton.Enabled = !busy;
            checkButton.Enabled = !busy;
            folderButton.Enabled = !busy;
            Cursor = busy ? Cursors.WaitCursor : Cursors.Default;
        }

        private void RunPatcher(string mode)
        {
            confirmPanel.Visible = false;
            successPanel.Visible = false;
            string kimi = KimiExecutable();
            string patcher = PatcherPath();
            if (!File.Exists(kimi))
            {
                statusLabel.Text = "Kimi Code не найден";
                statusLabel.ForeColor = Color.FromArgb(255, 153, 153);
                detailLabel.Text = kimi;
                return;
            }
            if (!File.Exists(patcher))
            {
                statusLabel.Text = "Патчер не найден";
                statusLabel.ForeColor = Color.FromArgb(255, 153, 153);
                detailLabel.Text = "Поместите patcher.mjs рядом с этой программой.";
                return;
            }
            if (mode != "--check" && !CloseKimiGracefully())
            {
                statusLabel.Text = "Не удалось закрыть Kimi Code";
                statusLabel.ForeColor = Color.FromArgb(255, 190, 110);
                detailLabel.Text = "Закройте приложение вручную, включая значок в трее, и повторите.";
                return;
            }

            SetBusy(true);
            statusLabel.Text = "Работаем…";
            statusLabel.ForeColor = Color.FromArgb(150, 190, 255);
            detailLabel.Text = mode == "--restore" ? "Восстанавливаем оригинальные файлы." : "Проверяем и применяем перевод.";
            Application.DoEvents();

            try
            {
                ProcessStartInfo start = new ProcessStartInfo();
                start.FileName = kimi;
                start.Arguments = "\"" + patcher + "\" " + mode;
                start.UseShellExecute = false;
                start.CreateNoWindow = true;
                start.RedirectStandardOutput = true;
                start.RedirectStandardError = true;
                start.EnvironmentVariables["ELECTRON_RUN_AS_NODE"] = "1";
                Process process = Process.Start(start);
                string output = process.StandardOutput.ReadToEnd();
                string error = process.StandardError.ReadToEnd();
                process.WaitForExit();
                string result = output + error;
                if (result.Contains("\"ok\":true"))
                {
                    string version = Regex.Match(result, "\"version\":\"([^\"]+)\"").Groups[1].Value;
                    string replacements = Regex.Match(result, "\"replacements\":(\\d+)").Groups[1].Value;
                    bool already = result.Contains("\"alreadyInstalled\":true");
                    statusLabel.Text = mode == "--restore" ? "Английский восстановлен" : already ? "Русский уже установлен" : mode == "--check" ? "Проверка выполнена" : "Русский установлен";
                    statusLabel.ForeColor = Color.FromArgb(106, 224, 164);
                    detailLabel.Text = already
                        ? string.Format("Kimi Code {0}. Дополнительная установка не требуется.", version)
                        : string.IsNullOrEmpty(replacements)
                            ? string.Format("Kimi Code {0}. Операция выполнена.", version)
                            : string.Format("Kimi Code {0}. Заменено строк: {1}.", version, replacements);
                    if (mode != "--check" && !already)
                    {
                        successTitle.Text = mode == "--restore" ? "Готово! Английский восстановлен" : "Готово! Русский установлен";
                        successDetail.Text = mode == "--restore" ? "Можно запускать Kimi Code на английском." : "Можно запускать Kimi Code на русском языке.";
                        successPanel.Visible = true;
                        successPanel.BringToFront();
                    }
                }
                else
                {
                    statusLabel.Text = "Операция не выполнена";
                    statusLabel.ForeColor = Color.FromArgb(255, 153, 153);
                    detailLabel.Text = result.Length > 180 ? result.Substring(0, 180) : result;
                }
            }
            catch (Exception exception)
            {
                statusLabel.Text = "Ошибка запуска";
                statusLabel.ForeColor = Color.FromArgb(255, 153, 153);
                detailLabel.Text = exception.Message;
            }
            finally
            {
                SetBusy(false);
            }
        }

        private string pendingMode;

        private void InstallClick(object sender, EventArgs e) { AskBeforeRun("--install", "Закрыть Kimi Code и установить русский язык?"); }
        private void RestoreClick(object sender, EventArgs e) { AskBeforeRun("--restore", "Закрыть Kimi Code и вернуть английский язык?"); }
        private void CheckClick(object sender, EventArgs e) { RunPatcher("--check"); }
        private void FolderClick(object sender, EventArgs e)
        {
            Process.Start("explorer.exe", "\"" + AppDomain.CurrentDomain.BaseDirectory + "\"");
        }

        private void AskBeforeRun(string mode, string message)
        {
            if (KimiIsRunning())
            {
                pendingMode = mode;
                confirmMessage.Text = message + "\nНезавершённые задачи будут сохранены в сессиях.";
                confirmPanel.Visible = true;
                confirmPanel.BringToFront();
                return;
            }
            RunPatcher(mode);
        }

        private void ConfirmContinueClick(object sender, EventArgs e)
        {
            string mode = pendingMode;
            confirmPanel.Visible = false;
            if (string.IsNullOrEmpty(mode)) return;
            RunPatcher(mode);
        }

        private void ConfirmCancelClick(object sender, EventArgs e)
        {
            confirmPanel.Visible = false;
            statusLabel.Text = "Отменено";
            statusLabel.ForeColor = Color.FromArgb(255, 190, 110);
            detailLabel.Text = "Kimi Code остался открытым.";
        }

        private void HideSuccessClick(object sender, EventArgs e)
        {
            successPanel.Visible = false;
        }

        private void OpenKimiClick(object sender, EventArgs e)
        {
            try
            {
                Process.Start(KimiExecutable());
                successPanel.Visible = false;
                statusLabel.Text = "Kimi Code запущен";
                detailLabel.Text = "Если язык не применился, перезапустите приложение ещё раз.";
            }
            catch (Exception exception)
            {
                detailLabel.Text = exception.Message;
            }
        }

        [STAThread]
        public static void Main()
        {
            Application.EnableVisualStyles();
            Application.SetCompatibleTextRenderingDefault(false);
            Application.Run(new LauncherForm());
        }
    }
}
